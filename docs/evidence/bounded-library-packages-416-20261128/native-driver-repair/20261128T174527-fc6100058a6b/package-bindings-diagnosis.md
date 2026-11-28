# Package metadata arithmetic advisories

During the native phase, `silver_package_bindings.spark` reported full coverage of the `Valid_Metadata` body with 2 flow and 61 proof checks, all informational. The containing unit reported 28 flow and 123 proof checks, all informational. Two `warn_error` records identify arithmetic reassociation at `silver_package_bindings.adb:69:36` and `85:49`. The frozen compiler auditor requires the source to belong to its map for the reporting unit. That map has no entry for `silver_package_bindings`. The full native command was still running when this unit was captured. [Exact source observations and proposed grouping](interim-package-bindings.json) · [Raw unit report](interim-package-bindings.spark.gz)

Both expressions are inside the same quantification over routine metadata.

* When `Count` is positive, the guard preceding line 69 establishes `1 ≤ Formal_First ≤ Parameter_Count ≤ 585`. Explicitly grouping `(Parameter_Count - Formal_First) + 1` retains the existing left association, nonnegative subtraction, inclusive count and short-circuit behavior on invalid records.
* Line 85, on the completed routine's positive-count branch, is reached after the count has been bounded by the previous expression. Thus `Formal_First + Count ≤ Parameter_Count + 1 ≤ 586`, and `(Formal_First + Count) - 1` computes the same inclusive final formal. The zero-count branch still avoids the quantified range.

The proposed four parentheses were applied in memory to identify an exact candidate for coordination. The current source hash is `21f668c90945d60b13939b06a71ca5eb4c634478cf3aa8140a0cf53a282dd9dc`. The two-site candidate hashes to `3d8b88c03e6f935ee3502bb62cce32f917dd78b9e393f7ffb61c25c972b82b2f`. The running compiler sources and auditor remain frozen.

The canonical focused selection is `dev.py prove --subprogram silver_package_bindings.ads:164`, followed by `--unit silver_package_bindings.adb` to check the actual advisory-producing unit. The package bindings body participates in Lean's authoritative source certificates. Its changed expression groups require corresponding typed-source and certificate checks through `Silver.PackageBindingsEquations` and `Silver.PackageBindingsSourceBridge` before another integrated checkpoint.
