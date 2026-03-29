/-
  Properties of restriction categories and coexponentials.

  First: basic derived properties of restriction categories.
  Then: the non-collapse theorem for restriction categories with
  both exponentials and coexponentials.
-/

import Coexp.Basic

namespace Coexp

variable {Obj : Type u} [RestrictionCategory Obj]

open Category RestrictionCategory

/-- Restriction morphisms are idempotent: R(f) ≫ R(f) = R(f) -/
theorem restrict_idem_comp {A B : Obj} (f : A ⟶ B) :
    (R(f) ≫ R(f)) = R(f) := by
  -- R3(f, f): R(R(f) ≫ f) = R(f) ≫ R(f)
  have h1 := R3 f f
  -- R1(f): R(f) ≫ f = f
  rw [R1 f] at h1
  -- h1 : R(f) = R(f) ≫ R(f)
  exact h1.symm

/-- Restriction of identity is identity: R(𝟙 A) = 𝟙 A -/
theorem restrict_id (A : Obj) : R(𝟙 A) = 𝟙 A := by
  -- R1(𝟙 A): R(𝟙 A) ≫ 𝟙 A = 𝟙 A
  have h1 := R1 (𝟙 A : A ⟶ A)
  -- comp_id: f ≫ 𝟙 A = f, so R(𝟙 A) ≫ 𝟙 A = R(𝟙 A)
  rw [comp_id] at h1
  -- h1 : R(𝟙 A) = 𝟙 A
  exact h1

/-- Restriction is idempotent: R(R(f)) = R(f) -/
theorem restrict_idempotent {A B : Obj} (f : A ⟶ B) :
    R(R(f)) = R(f) := by
  -- R3(f, R(f)): R(R(f) ≫ R(f)) = R(f) ≫ R(R(f))
  have h3 := R3 f (R(f))
  -- Rewrite using R(f) ≫ R(f) = R(f)
  rw [restrict_idem_comp f] at h3
  -- h3 : R(R(f)) = R(f) ≫ R(R(f))
  -- R2(R(f), f): R(R(f)) ≫ R(f) = R(f) ≫ R(R(f))
  have h2 := R2 (R(f)) f
  -- R1(R(f)): R(R(f)) ≫ R(f) = R(f)
  rw [R1 (R(f))] at h2
  -- h2 : R(f) = R(f) ≫ R(R(f))
  -- Combine: R(R(f)) = R(f) ≫ R(R(f)) = R(f)
  exact h3.trans h2.symm

end Coexp
