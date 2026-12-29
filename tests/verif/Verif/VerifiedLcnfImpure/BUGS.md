# Bugs and Deviations in the Impure LCNF Passes

Bugs remaining in `src/Lean/Compiler/LCNF/` while verifying the impure LCNF passes, followed by deliberate deviations in the verified copies under `Passes/`. Each bug is fixed only in the verified copy (never in `src/`). Issues that are unreachable under our pipeline preconditions (`ToImpureOk`, `ImpureTyped`, `NoProjectedClosure`) are omitted.

## Latent Bug (Unreachable in the Current Pipeline)

### Reversed `inc` order for `n > 1` in `eraseProjIncFor` (`ExpandResetReuse.lean`)

`eraseProjIncFor` collects kept instructions in reverse order. When erasing one increment from `let z := oproj[i] x; inc z n` with `n > 1`, it pushes the projection before `inc z (n - 1)`, so `keep.reverse` places `inc z (n - 1)` before the binding of `z` (use-before-def). This is unreachable in the current pipeline because `explicitRc` only emits `inc z 1` directly after `oproj` before a `reset` (and `coalesceRC` runs after `expandResetReuse`), but it is fixed in the verified copy because the standalone `expandResetReuse` proof does not rule out `n > 1`.

Fix: push `inc z (n - 1)` before the projection.

## Deliberate Deviations in the Verified Copies

* **Mocked environment extensions and `CoreM` calls (`SimpleGround.lean`, `Visibility.lean`, `SaveImpure.lean`, `PhaseExt.lean`)**: The verified copies register their own environment extensions (`simpleGroundDeclExt`, `*TransparentDeclsExt`, `declOrderExt`), keep `compileToSimpleGroundExpr` and `markDeclPublicRec` `partial` (preserving only the state/environment effects they touch), run `Decl.isTemplateLike` through an opaque `liftCoreM`, use `StateT` for `DetectM`, and omit base/mono `getLocalDeclAt?` lookups and trace class registration.
