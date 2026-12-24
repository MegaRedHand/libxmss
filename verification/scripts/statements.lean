import Libxmss

/-! `#statements x y` prints the theorems `x` and `y`, then every definition of `Libxmss/` that
their statements need, however indirectly: a statement is as good as its definitions. The ones of
the model are left out, since `make check-model` pins them, and so are the specification's, which
the lake manifest pins. Used by `check_statements.py`. -/

open Lean Elab Command

/-- The constants of `Libxmss/`, except the model's, that `todo` needs, in the order found. -/
partial def needed (env : Environment) (found : Array Name) : List Name → Array Name
  | [] => found
  | decl :: todo =>
    let ours := match env.getModuleIdxFor? decl with
      | some i => let m := env.header.moduleNames[i.toNat]!
        (`Libxmss).isPrefixOf m && !(`Libxmss.Code).isPrefixOf m
      | none => false
    if !ours || found.contains decl then needed env found todo
    else match env.find? decl with
      | some (.thmInfo _) | none => needed env found todo
      | some info => needed env (found.push decl) (info.getUsedConstantsAsSet.toList ++ todo)

elab "#statements " ids:ident* : command => do
  let env ← getEnv
  let mut types := []
  for id in ids do
    let some (.thmInfo info) := env.find? id.getId | throwError "missing theorem: {id.getId}"
    elabCommand (← `(#check $id))
    types := types ++ info.type.getUsedConstants.toList
  for decl in needed env #[] types do
    -- Lean prints a matcher as the `match` of the definition that uses it.
    unless Meta.isMatcherCore env decl do elabCommand (← `(#print $(mkIdent decl)))

set_option format.width 100
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
