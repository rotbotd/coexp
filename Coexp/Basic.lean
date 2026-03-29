/-
  Coexponential Objects in Categories with Partiality

  Goal: formalize coexponential objects in a setting where the standard
  collapse (bicartesian closed ≅ trivial) is avoided via partiality.

  Approach: restriction categories (Cockett-Lack) as the foundation for
  partial maps, then define coexponentials via the dual of the exponential
  adjunction in this partial setting.
-/

universe u v

namespace Coexp

/-- A category with hom-sets in Type v and objects in Type u -/
class Category (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom A B → Hom B C → Hom A C
  id_comp : {A B : Obj} → (f : Hom A B) → comp (id A) f = f
  comp_id : {A B : Obj} → (f : Hom A B) → comp f (id B) = f
  assoc : {A B C D : Obj} → (f : Hom A B) → (g : Hom B C) → (h : Hom C D) →
    comp (comp f g) h = comp f (comp g h)

open Category

notation:90 A " ⟶ " B => Category.Hom A B
notation:80 f " ≫ " g => Category.comp f g
notation "𝟙" => Category.id

/-- A restriction structure on a category (Cockett-Lack 2002).
    The restriction operator R(f) : A → A gives "the domain where f is defined."

    Axioms:
    R1: R(f) ≫ f = f             (f is defined wherever f is defined)
    R2: R(f) ≫ R(g) = R(g) ≫ R(f)   (restriction idempotents commute, same domain)
    R3: R(R(f) ≫ g) = R(f) ≫ R(g)   (restriction of restricted = restrict then restrict, same domain)
    R4: f ≫ R(g) = R(f ≫ g) ≫ f      (f:A→B, g:B→C, restriction pulls back through composition)
-/
class RestrictionCategory (Obj : Type u) extends Category Obj where
  restrict : {A B : Obj} → Hom A B → Hom A A
  R1 : {A B : Obj} → (f : Hom A B) → comp (restrict f) f = f
  R2 : {A B C : Obj} → (f : Hom A B) → (g : Hom A C) →
    comp (restrict f) (restrict g) = comp (restrict g) (restrict f)
  R3 : {A B C : Obj} → (f : Hom A B) → (g : Hom A C) →
    restrict (comp (restrict f) g) = comp (restrict f) (restrict g)
  R4 : {A B C : Obj} → (f : Hom A B) → (g : Hom B C) →
    comp f (restrict g) = comp (restrict (comp f g)) f

open RestrictionCategory

notation "R(" f ")" => RestrictionCategory.restrict f

/-- A morphism is total if its restriction is the identity -/
def IsTotal {Obj : Type u} [RestrictionCategory Obj] {A B : Obj} (f : A ⟶ B) : Prop :=
  R(f) = 𝟙 A

/-- Products in a category -/
class HasProducts (Obj : Type u) [Category Obj] where
  prod : Obj → Obj → Obj
  fst : {A B : Obj} → prod A B ⟶ A
  snd : {A B : Obj} → prod A B ⟶ B
  pair : {A B C : Obj} → (C ⟶ A) → (C ⟶ B) → (C ⟶ prod A B)
  pair_fst : {A B C : Obj} → (f : C ⟶ A) → (g : C ⟶ B) →
    ((pair f g) ≫ fst) = f
  pair_snd : {A B C : Obj} → (f : C ⟶ A) → (g : C ⟶ B) →
    ((pair f g) ≫ snd) = g
  pair_unique : {A B C : Obj} → (h : C ⟶ prod A B) →
    pair (h ≫ fst) (h ≫ snd) = h

open HasProducts

notation:70 A " ×ₒ " B => HasProducts.prod A B

/-- Coproducts in a category -/
class HasCoproducts (Obj : Type u) [Category Obj] where
  coprod : Obj → Obj → Obj
  inl : {A B : Obj} → A ⟶ coprod A B
  inr : {A B : Obj} → B ⟶ coprod A B
  copair : {A B C : Obj} → (A ⟶ C) → (B ⟶ C) → (coprod A B ⟶ C)
  copair_inl : {A B C : Obj} → (f : A ⟶ C) → (g : B ⟶ C) →
    (inl ≫ (copair f g)) = f
  copair_inr : {A B C : Obj} → (f : A ⟶ C) → (g : B ⟶ C) →
    (inr ≫ (copair f g)) = g
  copair_unique : {A B C : Obj} → (h : coprod A B ⟶ C) →
    copair (inl ≫ h) (inr ≫ h) = h

open HasCoproducts

notation:70 A " ⊕ " B => HasCoproducts.coprod A B

/-- Terminal object -/
class HasTerminal (Obj : Type u) [Category Obj] where
  terminal : Obj
  toTerminal : (A : Obj) → A ⟶ terminal
  toTerminal_unique : {A : Obj} → (f g : A ⟶ terminal) → f = g

notation "𝟏" => HasTerminal.terminal

/-- Initial object -/
class HasInitial (Obj : Type u) [Category Obj] where
  initial : Obj
  fromInitial : (A : Obj) → initial ⟶ A
  fromInitial_unique : {A : Obj} → (f g : initial ⟶ A) → f = g

notation "𝟎" => HasInitial.initial

/-- Exponential objects (cartesian closed structure).
    exp A B represents B^A, the "function space" from A to B.
    Universal property: Hom(C × A, B) ≅ Hom(C, B^A) -/
class HasExponentials (Obj : Type u) [Category Obj] [HasProducts Obj] where
  exp : Obj → Obj → Obj
  eval : {A B : Obj} → HasProducts.prod (exp A B) A ⟶ B
  curry : {A B C : Obj} → (HasProducts.prod C A ⟶ B) → (C ⟶ exp A B)
  uncurry : {A B C : Obj} → (C ⟶ exp A B) → (HasProducts.prod C A ⟶ B)
  curry_eval : {A B C : Obj} → (f : HasProducts.prod C A ⟶ B) →
    uncurry (curry f) = f
  eval_curry : {A B C : Obj} → (g : C ⟶ exp A B) →
    curry (uncurry g) = g

open HasExponentials

notation:60 B " ^ " A => HasExponentials.exp A B

/-- Coexponential objects in a restriction category.
    coexp A C represents A\C, "A with C discharged."

    The key insight: we work in a restriction category (partial maps),
    so the universal property involves partial morphisms.

    Universal property: partial maps A → B ⊕ C correspond to
    total maps (A\C) → B.

    This is the dual of currying, but mediated by partiality:
    - curry:   C × A → B  ≅  C → B^A         (total both sides)
    - cocurry: A → B ⊕ C  ≅  (A\C) → B       (partial on left, total on right)

    The partiality on the left is what prevents the collapse.
-/
class HasCoexponentials (Obj : Type u) [RestrictionCategory Obj]
    [HasCoproducts Obj] where
  coexp : Obj → Obj → Obj
  coeval : {A C : Obj} → A ⟶ (coexp A C) ⊕ C
  cocurry : {A B C : Obj} → (f : A ⟶ B ⊕ C) → (coexp A C ⟶ B)
  uncocurry : {A B C : Obj} → (g : coexp A C ⟶ B) → (A ⟶ B ⊕ C)
  cocurry_coeval : {A B C : Obj} → (f : A ⟶ B ⊕ C) →
    uncocurry (cocurry f) = f
  coeval_cocurry : {A B C : Obj} → (g : coexp A C ⟶ B) →
    cocurry (uncocurry g) = g

open HasCoexponentials

notation:60 A " \\ " C => HasCoexponentials.coexp A C

/-- Restriction products (lax products in a restriction category).
    Unlike categorical products, pairing only works when
    both morphisms have the same restriction (domain of definedness).

    This is the key structural difference that prevents collapse:
    the classical collapse proof requires unrestricted pairing. -/
class HasRestrictionProducts (Obj : Type u) [RestrictionCategory Obj] where
  rprod : Obj → Obj → Obj
  rfst : {A B : Obj} → rprod A B ⟶ A
  rsnd : {A B : Obj} → rprod A B ⟶ B
  /-- Pairing requires equal restrictions: R(f) = R(g) -/
  rpair : {A B C : Obj} → (f : C ⟶ A) → (g : C ⟶ B) →
    R(f) = R(g) → (C ⟶ rprod A B)
  rpair_fst : {A B C : Obj} → (f : C ⟶ A) → (g : C ⟶ B) →
    (h : R(f) = R(g)) → ((rpair f g h) ≫ rfst) = f
  rpair_snd : {A B C : Obj} → (f : C ⟶ A) → (g : C ⟶ B) →
    (h : R(f) = R(g)) → ((rpair f g h) ≫ rsnd) = g
  /-- Projections are total -/
  rfst_total : {A B : Obj} → IsTotal (rfst : rprod A B ⟶ A)
  rsnd_total : {A B : Obj} → IsTotal (rsnd : rprod A B ⟶ B)

open HasRestrictionProducts

notation:70 A " ⊗ᵣ " B => HasRestrictionProducts.rprod A B

end Coexp
