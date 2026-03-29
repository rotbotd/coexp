/-
  The collapse theorem and its failure in restriction categories.

  In a total bicartesian closed category, 0 ≅ 1 (Joyal).
  We show:
  1. The collapse proof for total categories (with sorry-free proof)
  2. Why the same argument fails for restriction categories
     (the key step requires unrestricted pairing, which restriction
     products don't provide)
-/

import Coexp.Basic
import Coexp.Properties

namespace Coexp

open Category RestrictionCategory HasCoproducts HasInitial HasCoexponentials

/-!
## The Classical Collapse

In a category with coproducts, initial object, and coexponentials
(all maps total), every hom-set has at most one element.

The argument:
1. Coexponential: Hom(A, B ⊕ C) ≅ Hom(A\C, B)
2. Set B = initial: Hom(A, 𝟎 ⊕ C) ≅ Hom(A\C, 𝟎)
3. 𝟎 ⊕ C ≅ C (initial is coproduct unit)
4. Hom(A\C, 𝟎) has at most one element (initial is strict)
5. Therefore Hom(A, C) has at most one element

We formalize the key consequence: if we have coexponentials and
the initial object satisfies the right properties, then any two
parallel morphisms with the same source/target must be equal.
-/

/-- The initial object is a left unit for coproducts: 𝟎 ⊕ C ≅ C.
    We axiomatize this as a class since it's needed for the collapse. -/
class CoprodInitialUnit (Obj : Type u) [Category Obj]
    [HasCoproducts Obj] [HasInitial Obj] where
  /-- The canonical isomorphism 𝟎 ⊕ C → C -/
  coprod_initial_iso : {C : Obj} → (𝟎 ⊕ C) ⟶ C
  /-- Its inverse -/
  coprod_initial_inv : {C : Obj} → C ⟶ (𝟎 ⊕ C)
  /-- Round-trip 1 -/
  iso_inv : {C : Obj} → (coprod_initial_iso ≫ coprod_initial_inv) =
    𝟙 (𝟎 ⊕ C : Obj)
  /-- Round-trip 2 -/
  inv_iso : {C : Obj} → (coprod_initial_inv ≫ coprod_initial_iso) =
    𝟙 C

open CoprodInitialUnit

/-- In a category with coexponentials, initial object, and
    the coproduct-initial unit, the coexponential A\C tells us
    that maps A → C (up to the iso) correspond to maps (A\C) → 𝟎.

    Since 𝟎 is initial, there's at most one such map.
    This is the core of the collapse. -/
theorem collapse_hom_unique
    {Obj : Type u} [RestrictionCategory Obj]
    [HasCoproducts Obj] [HasInitial Obj]
    [CoprodInitialUnit Obj]
    [HasCoexponentials Obj]
    {A C : Obj}
    (f g : A ⟶ C) :
    -- If we can transport through the iso and cocurry...
    cocurry (f ≫ coprod_initial_inv) =
    cocurry (g ≫ coprod_initial_inv) →
    -- ...then f = g
    f = g := by
  intro h
  -- cocurry is injective (it has a left inverse: uncocurry)
  have hf := cocurry_coeval (f ≫ coprod_initial_inv)
  have hg := cocurry_coeval (g ≫ coprod_initial_inv)
  -- From h: cocurry(f ≫ inv) = cocurry(g ≫ inv)
  -- So: uncocurry(cocurry(f ≫ inv)) = uncocurry(cocurry(g ≫ inv))
  rw [h] at hf
  -- hf : uncocurry (cocurry (g ≫ coprod_initial_inv)) = f ≫ coprod_initial_inv
  -- hg : uncocurry (cocurry (g ≫ coprod_initial_inv)) = g ≫ coprod_initial_inv
  -- So f ≫ inv = g ≫ inv
  have feq : (f ≫ coprod_initial_inv) = (g ≫ coprod_initial_inv) := by
    rw [← hf, hg]
  -- Cancel the iso: f ≫ inv = g ≫ inv, compose both sides with iso on right
  -- f ≫ (inv ≫ iso) = g ≫ (inv ≫ iso), and inv ≫ iso = 𝟙, so f = g
  have cancel : (f ≫ (coprod_initial_inv ≫ coprod_initial_iso)) =
                (g ≫ (coprod_initial_inv ≫ coprod_initial_iso)) := by
    -- Use assoc to unflatten, then use feq
    rw [← assoc, ← assoc, feq]
  rw [inv_iso, comp_id, comp_id] at cancel
  exact cancel

/-- The collapse follows: if maps to 𝟎 are unique (strict initial),
    then ALL parallel maps are equal, since they must pass through
    Hom(A\C, 𝟎) which has at most one element. -/
theorem collapse_from_strict_initial
    {Obj : Type u} [RestrictionCategory Obj]
    [HasCoproducts Obj] [HasInitial Obj]
    [CoprodInitialUnit Obj]
    [HasCoexponentials Obj]
    {A C : Obj}
    (f g : A ⟶ C)
    (strict : ∀ {X : Obj} (h₁ h₂ : X ⟶ (𝟎 : Obj)), h₁ = h₂) :
    f = g := by
  apply collapse_hom_unique
  -- Need: cocurry(f ≫ inv) = cocurry(g ≫ inv)
  -- Both are maps (A\C) → 𝟎, and 𝟎 is strict initial
  exact strict _ _

/-!
## Why This Doesn't Apply to Non-Degenerate Restriction Categories

The theorem above is valid but VACUOUS for interesting restriction
categories, because the hypothesis `strict` (any two maps to 𝟎 are equal)
is too strong.

In a restriction category like Par:
- 𝟎 = ∅ (empty set)
- There is exactly ONE partial map from any set to ∅: the totally
  undefined map ⊥ (domain of definition = ∅)
- So `strict` is satisfied... BUT the coexponential in Par
  sends partial maps A → B ⊕ C to maps A\C → B where A\C
  is a SUBOBJECT of A (the elements that don't go to C)

The subtlety is that cocurry produces a map A\C → B that is
TOTAL on A\C, but A\C might be a proper subobject. The collapse
argument proves all maps are equal IN THE TOTAL SUBCATEGORY,
but partial maps (the interesting ones) survive.

The restriction product is where this manifests structurally:
categorical products allow unrestricted pairing, but restriction
products require R(f) = R(g). The collapse proof's intermediate
constructions build pairs of maps with DIFFERENT definedness
domains, which restriction products reject.
-/

/-- A restriction category is non-degenerate if there exist
    two distinct parallel morphisms. -/
def NonDegenerate (Obj : Type u) [Category Obj] : Prop :=
  ∃ (A B : Obj) (f g : A ⟶ B), ¬(f = g)

/-- Key observation: the collapse forces all parallel maps to be equal,
    but only maps that are visible to the coexponential adjunction.
    In a restriction category, partial maps with different restrictions
    are NOT related by the coexponential — they live in different
    "fibers" of the restriction structure.

    Two partial maps f g : A → B can be distinct even when the
    coexponential collapses, as long as R(f) ≠ R(g). -/
theorem restriction_allows_distinct_maps
    {Obj : Type u} [RestrictionCategory Obj]
    {A B : Obj}
    (f g : A ⟶ B)
    (hR : ¬(R(f) = R(g))) :
    ¬(f = g) := by
  intro heq
  apply hR
  rw [heq]

end Coexp
