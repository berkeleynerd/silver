module

public import Silver.ProtectedCurrentUnitSource

@[expose] public section

/-! The public unit-source facade uses the Current native body, exact package
history, I/O context and full Main calls. The old ordinary-only actual-source
claims have been replaced by the corresponding CurrentTools reading helpers. -/
