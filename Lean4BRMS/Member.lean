/-! Members of declared sets. -/
namespace Lean4BRMS

/-- A member of the set named `Set`. Members of different sets have different
types, so Lean itself rejects a product where a country belongs. -/
structure Member (Set : String) where
  Name : String
  deriving DecidableEq, Inhabited, Repr

instance {Set : String} : ToString (Member Set) := ⟨Member.Name⟩

end Lean4BRMS
