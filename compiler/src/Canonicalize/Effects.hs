{-# LANGUAGE OverloadedStrings #-}
module Canonicalize.Effects
  ( canonicalize
  , checkPayload
  )
  where

import qualified Data.ByteString as BS
import qualified Data.Char as Char
import qualified Data.Foldable as F
import qualified Data.Map as Map
import qualified Data.Name as Name

import qualified AST.Canonical as Can
import qualified AST.Source as Src
import qualified AST.Utils.Type as Type
import qualified Canonicalize.Environment as Env
import qualified Canonicalize.Type as Type
import qualified Elm.ModuleName as ModuleName
import qualified Reporting.Annotation as A
import qualified Reporting.Error.Canonicalize as Error
import qualified Reporting.Result as Result
import qualified System.Directory as Dir
import System.IO.Unsafe (unsafePerformIO)



-- RESULT


type Result i w a =
  Result.Result i w Error.Error a



-- CANONICALIZE


canonicalize
  :: Name.Name
  -> Maybe FilePath
  -> Env.Env
  -> [A.Located Src.Value]
  -> Map.Map Name.Name union
  -> Map.Map Name.Name Can.Alias
  -> Src.Effects
  -> Result i w Can.Effects
canonicalize moduleName maybePath env values unions aliases effects =
  case effects of
    Src.NoEffects ->
      Result.ok Can.NoEffects

    Src.Ports ports ->
      do  pairs <- traverse (canonicalizePort env) ports
          return $ Can.Ports (Map.fromList pairs)

    Src.Component region compDecl ports ->
      let
        dict = Map.fromList (map toNameRegion values)
        msgName = A.toValue (Src._compMsg compDecl)
        standardFuncs = ["init", "update", "view", "subscriptions", "onPropsChange"]
      in
      do  msg <- verifyEffectType (Src._compMsg compDecl) unions
          props <- verifyPropsType (Src._compProps compDecl) aliases
          initR <- verifyManager region dict "init"
          updateR <- verifyManager region dict "update"
          viewR <- verifyManager region dict "view"
          subsR <- verifyManager region dict "subscriptions"
          propsChangeR <- verifyManager region dict "onPropsChange"
          let ctor = deriveCtorName moduleName

          -- Scan for component commands and subscriptions from both:
          -- 1. Annotation-only declarations (parsed as ports)
          -- 2. Regular value declarations with effect signatures
          let otherValues = filter (isNotStandardFunc standardFuncs) values
          valueEffects <- traverse (detectComponentEffect env msgName) otherValues
          portEffects <- traverse (detectComponentPortEffect env msgName) ports
          let cmds = [(n, t) | Just (CompCmd n t) <- valueEffects ++ portEffects]
          let subs = [(n, t) | Just (CompSub n t) <- valueEffects ++ portEffects]

          -- Read .elm.js file if there are commands or subscriptions
          jsSource <- if null cmds && null subs
            then Result.ok Nothing
            else readElmJsFile region maybePath cmds subs

          return $ Can.Component $ Can.ComponentDecl
            msg props initR updateR viewR subsR propsChangeR ctor
            cmds subs jsSource

    Src.Manager region manager ->
      let dict = Map.fromList (map toNameRegion values) in
      Can.Manager
        <$> verifyManager region dict "init"
        <*> verifyManager region dict "onEffects"
        <*> verifyManager region dict "onSelfMsg"
        <*>
          case manager of
            Src.Cmd cmdType ->
              Can.Cmd
                <$> verifyEffectType cmdType unions
                <*  verifyManager region dict "cmdMap"

            Src.Sub subType ->
              Can.Sub
                <$> verifyEffectType subType unions
                <*  verifyManager region dict "subMap"

            Src.Fx cmdType subType ->
              Can.Fx
                <$> verifyEffectType cmdType unions
                <*> verifyEffectType subType unions
                <*  verifyManager region dict "cmdMap"
                <*  verifyManager region dict "subMap"



-- CANONICALIZE PORT


canonicalizePort :: Env.Env -> Src.Port -> Result i w (Name.Name, Can.Port)
canonicalizePort env (Src.Port (A.At region portName) tipe) =
  do  (Can.Forall freeVars ctipe) <- Type.toAnnotation env tipe
      case reverse (Type.delambda (Type.deepDealias ctipe)) of
        Can.TType home name [msg] : revArgs
           | home == ModuleName.cmd && name == Name.cmd ->
                case revArgs of
                  [] ->
                    Result.throw (Error.PortTypeInvalid region portName Error.CmdNoArg)

                  [outgoingType] ->
                    case msg of
                      Can.TVar _ ->
                        case checkPayload outgoingType of
                          Right () ->
                            Result.ok (portName, Can.Outgoing freeVars outgoingType ctipe)

                          Left (badType, err) ->
                            Result.throw (Error.PortPayloadInvalid region portName badType err)

                      _ ->
                        Result.throw (Error.PortTypeInvalid region portName Error.CmdBadMsg)

                  _ ->
                    Result.throw (Error.PortTypeInvalid region portName (Error.CmdExtraArgs (length revArgs)))

            | home == ModuleName.sub && name == Name.sub ->
                case revArgs of
                  [Can.TLambda incomingType (Can.TVar msg1)] ->
                    case msg of
                      Can.TVar msg2 | msg1 == msg2 ->
                        case checkPayload incomingType of
                          Right () ->
                            Result.ok (portName, Can.Incoming freeVars incomingType ctipe)

                          Left (badType, err) ->
                            Result.throw (Error.PortPayloadInvalid region portName badType err)

                      _ ->
                        Result.throw (Error.PortTypeInvalid region portName Error.SubBad)

                  _ ->
                    Result.throw (Error.PortTypeInvalid region portName Error.SubBad)

        _ ->
          Result.throw (Error.PortTypeInvalid region portName Error.NotCmdOrSub)



-- VERIFY MANAGER


verifyEffectType :: A.Located Name.Name -> Map.Map Name.Name a -> Result i w Name.Name
verifyEffectType (A.At region name) unions =
  if Map.member name unions then
    Result.ok name
  else
    Result.throw (Error.EffectNotFound region name)


toNameRegion :: A.Located Src.Value -> (Name.Name, A.Region)
toNameRegion (A.At _ (Src.Value (A.At region name) _ _ _)) =
  (name, region)


verifyManager :: A.Region -> Map.Map Name.Name A.Region -> Name.Name -> Result i w A.Region
verifyManager tagRegion values name =
  case Map.lookup name values of
    Just region ->
      Result.ok region

    Nothing ->
      Result.throw (Error.EffectFunctionNotFound tagRegion name)


verifyPropsType :: A.Located Name.Name -> Map.Map Name.Name Can.Alias -> Result i w Name.Name
verifyPropsType (A.At region name) aliases =
  case Map.lookup name aliases of
    Just (Can.Alias vars _) ->
      if length vars == 1 then
        Result.ok name
      else
        Result.throw (Error.ComponentPropsNotParameterized region name)

    Nothing ->
      Result.throw (Error.ComponentPropsNotFound region name)


deriveCtorName :: Name.Name -> Name.Name
deriveCtorName moduleName =
  case Name.toChars moduleName of
    [] -> moduleName
    chars ->
      let lastSegment = reverse $ takeWhile (/= '.') $ reverse chars
      in case lastSegment of
        [] -> moduleName
        (c:rest) -> Name.fromChars (Char.toLower c : rest)



-- DETECT COMPONENT EFFECTS


data ComponentEffect
  = CompCmd Name.Name Can.Type    -- command name and payload type
  | CompSub Name.Name Can.Type    -- subscription name and payload type


isNotStandardFunc :: [Name.Name] -> A.Located Src.Value -> Bool
isNotStandardFunc standard (A.At _ (Src.Value (A.At _ name) _ _ _)) =
  not (elem name standard)


detectComponentEffect
  :: Env.Env
  -> Name.Name
  -> A.Located Src.Value
  -> Result i w (Maybe ComponentEffect)
detectComponentEffect env msgName (A.At _ (Src.Value (A.At region name) _ _ maybeTipe)) =
  case maybeTipe of
    Nothing ->
      Result.ok Nothing

    Just srcType ->
      do  (Can.Forall _ ctipe) <- Type.toAnnotation env srcType
          let dealiased = Type.deepDealias ctipe
          case classifyComponentEffect msgName dealiased of
            Nothing ->
              Result.ok Nothing

            Just (CmdEffect payloadType) ->
              case checkPayload payloadType of
                Right () ->
                  Result.ok (Just (CompCmd name payloadType))
                Left (badType, err) ->
                  Result.throw (Error.PortPayloadInvalid region name badType err)

            Just (SubEffect payloadType) ->
              case checkPayload payloadType of
                Right () ->
                  Result.ok (Just (CompSub name payloadType))
                Left (badType, err) ->
                  Result.throw (Error.PortPayloadInvalid region name badType err)


detectComponentPortEffect
  :: Env.Env
  -> Name.Name
  -> Src.Port
  -> Result i w (Maybe ComponentEffect)
detectComponentPortEffect env msgName (Src.Port (A.At region name) srcType) =
  do  (Can.Forall _ ctipe) <- Type.toAnnotation env srcType
      let dealiased = Type.deepDealias ctipe
      case classifyComponentEffect msgName dealiased of
        Nothing ->
          Result.ok Nothing

        Just (CmdEffect payloadType) ->
          case checkPayload payloadType of
            Right () ->
              Result.ok (Just (CompCmd name payloadType))
            Left (badType, err) ->
              Result.throw (Error.PortPayloadInvalid region name badType err)

        Just (SubEffect payloadType) ->
          case checkPayload payloadType of
            Right () ->
              Result.ok (Just (CompSub name payloadType))
            Left (badType, err) ->
              Result.throw (Error.PortPayloadInvalid region name badType err)


data EffectKind
  = CmdEffect Can.Type    -- payload type for command
  | SubEffect Can.Type    -- payload type for subscription


-- Classify a function type as a component command, subscription, or neither.
-- Command pattern: payloadType -> Cmd (ComponentMsg Msg parentMsg)
-- Zero-arg command: Cmd (ComponentMsg Msg parentMsg)
-- Subscription pattern: (payloadType -> Msg) -> Sub (ComponentMsg Msg parentMsg)
classifyComponentEffect :: Name.Name -> Can.Type -> Maybe EffectKind
classifyComponentEffect msgName tipe =
  case tipe of
    Can.TLambda argType (Can.TType retHome retName [componentMsgType]) ->
      if retHome == ModuleName.cmd && retName == Name.cmd && isComponentMsgType msgName componentMsgType
      then
        -- Command: someType -> Cmd (ComponentMsg Msg parentMsg)
        Just (CmdEffect argType)
      else if retHome == ModuleName.sub && retName == Name.sub && isComponentMsgType msgName componentMsgType
      then
        -- Subscription: (someType -> Msg) -> Sub (ComponentMsg Msg parentMsg)
        case argType of
          Can.TLambda payloadType msgResult ->
            if isLocalMsgType msgName msgResult
            then Just (SubEffect payloadType)
            else Nothing
          _ ->
            Nothing
      else
        Nothing

    -- Zero-argument command: Cmd (ComponentMsg Msg parentMsg)
    Can.TType retHome retName [componentMsgType]
      | retHome == ModuleName.cmd && retName == Name.cmd && isComponentMsgType msgName componentMsgType ->
        Just (CmdEffect Can.TUnit)

    _ ->
      Nothing


-- Check if a type is `ComponentMsg Msg parentMsg` where Msg is the component's msg type
isComponentMsgType :: Name.Name -> Can.Type -> Bool
isComponentMsgType msgName tipe =
  case tipe of
    Can.TType home name [msgArg, _parentMsgArg] ->
      home == ModuleName.browserComponent && name == "ComponentMsg" && isLocalMsgType msgName msgArg
    Can.TAlias home name _ _ ->
      home == ModuleName.browserComponent && name == "ComponentMsg"
    _ ->
      False


-- Check if a type refers to the component's local Msg type
isLocalMsgType :: Name.Name -> Can.Type -> Bool
isLocalMsgType msgName tipe =
  case tipe of
    Can.TType _ name [] -> name == msgName
    _ -> False


-- READ .elm.js FILE


readElmJsFile
  :: A.Region
  -> Maybe FilePath
  -> [(Name.Name, Can.Type)]
  -> [(Name.Name, Can.Type)]
  -> Result i w (Maybe BS.ByteString)
readElmJsFile region maybePath _cmds _subs =
  case maybePath of
    Nothing ->
      -- No file path available (e.g. REPL), skip .elm.js reading
      Result.ok Nothing

    Just elmPath ->
      let
        jsPath = elmPath ++ ".js"
        exists = unsafePerformIO (Dir.doesFileExist jsPath)
      in
      if exists then
        let content = unsafePerformIO (BS.readFile jsPath)
        in Result.ok (Just content)
      else
        Result.throw (Error.ComponentJsFileMissing region (Name.fromChars jsPath))



-- CHECK PAYLOAD TYPES


checkPayload :: Can.Type -> Either (Can.Type, Error.InvalidPayload) ()
checkPayload tipe =
  case tipe of
    Can.TAlias _ _ args aliasedType ->
      checkPayload (Type.dealias args aliasedType)

    Can.TType home name args ->
      case args of
        []
          | isJson home name -> Right ()
          | isString home name -> Right ()
          | isIntFloatBool home name -> Right ()

        [arg]
          | isList  home name -> checkPayload arg
          | isMaybe home name -> checkPayload arg
          | isArray home name -> checkPayload arg

        _ ->
          Left (tipe, Error.UnsupportedType name)

    Can.TUnit ->
        Right ()

    Can.TTuple a b maybeC ->
        do  checkPayload a
            checkPayload b
            case maybeC of
              Nothing ->
                Right ()

              Just c ->
                checkPayload c

    Can.TVar name ->
        Left (tipe, Error.TypeVariable name)

    Can.TLambda _ _ ->
        Left (tipe, Error.Function)

    Can.TRecord _ (Just _) ->
        Left (tipe, Error.ExtendedRecord)

    Can.TRecord fields Nothing ->
        F.traverse_ checkFieldPayload fields


checkFieldPayload :: Can.FieldType -> Either (Can.Type, Error.InvalidPayload) ()
checkFieldPayload (Can.FieldType _ tipe) =
  checkPayload tipe


isIntFloatBool :: ModuleName.Canonical -> Name.Name -> Bool
isIntFloatBool home name =
  home == ModuleName.basics
  &&
  (name == Name.int || name == Name.float || name == Name.bool)


isString :: ModuleName.Canonical -> Name.Name -> Bool
isString home name =
  home == ModuleName.string
  &&
  name == Name.string


isJson :: ModuleName.Canonical -> Name.Name -> Bool
isJson home name =
  home == ModuleName.jsonEncode
  &&
  name == Name.value


isList :: ModuleName.Canonical -> Name.Name -> Bool
isList home name =
  home == ModuleName.list
  &&
  name == Name.list


isMaybe :: ModuleName.Canonical -> Name.Name -> Bool
isMaybe home name =
  home == ModuleName.maybe
  &&
  name == Name.maybe


isArray :: ModuleName.Canonical -> Name.Name -> Bool
isArray home name =
  home == ModuleName.array
  &&
  name == Name.array
