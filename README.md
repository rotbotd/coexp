# Coexponential Objects in Restriction Categories

A Lean 4 formalization of coexponential objects in restriction categories, exploring the categorical foundations of effect systems and partial computation.

## What are coexponentials?

**Exponential objects** (function types) arise from the adjunction: `Hom(C × A, B) ≅ Hom(C, B^A)` — this is currying.

**Coexponential objects** are the dual: `Hom(A, B ⊕ C) ≅ Hom(A\C, B)` — this is *cocurrying*. The coexponential `A\C` represents "A with the C-possibility removed."

In a total setting, having both exponentials and coexponentials forces the category to collapse (0 ≅ 1). We work in **restriction categories** (Cockett-Lack 2002) — categories of partial maps — where the partiality prevents this collapse.

## Why does this matter?

The coexponential gives a categorical semantics for:

- **Effect discharge**: if `A → B ⊕ C` is a computation that might produce B or raise effect C, then `A\C → B` is the computation after effect C has been handled
- **Partial pattern matching**: coexponentials arise from *partial induction* on coproducts — handling some cases and refining the type by removing handled constructors
- **Session types**: a process that sends C and continues as B is modeled by the coexponential structure

## Formalization

### Definitions (`Coexp/Basic.lean`)
- `Category` — basic category with composition and identity
- `RestrictionCategory` — Cockett-Lack restriction structure (axioms R1-R4)
- `HasProducts`, `HasCoproducts`, `HasTerminal`, `HasInitial`
- `HasExponentials` — cartesian closed structure
- `HasCoexponentials` — cocartesian closed structure in a restriction category

### Theorems (`Coexp/Properties.lean`)
- `restrict_idem_comp` — restriction morphisms are idempotent: `R(f) ≫ R(f) = R(f)`
- `restrict_id` — restriction of identity is identity: `R(𝟙 A) = 𝟙 A`
- `restrict_idempotent` — restriction operator is idempotent: `R(R(f)) = R(f)`

All proofs are complete (zero `sorry`).

## Building

Requires Lean 4.29.0+ (install via [elan](https://github.com/leanprover/elan)):

```bash
lake build
```

## References

- Cockett, J.R.B. and Lack, S. (2002). "Restriction categories I: Categories of partial maps." *Theoretical Computer Science*, 270(1):223–259.
- Cockett, J.R.B. and Lack, S. (2007). "Restriction categories III: Colimits, partial limits and extensivity." *Mathematical Structures in Computer Science*, 17(4):775–817.

## License

MIT
