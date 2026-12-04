# External Main task with a package expression function

The missing concrete Main observation is now retained for an admitted
three-unit program. Managed Linux producer run
`20261130T233042-f290d042986c` passed in 6.082 seconds on guest CPU 5, with one
worker. Main initializes `X : Integer := Ops.Read` and performs `R := 7 / X`
only under `X > 0`. The package completes `Read` as the expression `(State)`;
it also contains an expression function, an ordinary function and an unused
Boolean expression function. The original files, GPR, complete reports, Main
SMT task and session are compressed with hashes in
[the manifest](artifact-manifest.json).

`silver check` accepts these original three unit files. Its binary digest and
exact output are in [the inventory](inventory.json). The native producer run
is an experimental application observation, not a complete Silver compile,
compiler audit or universal assurance checkpoint. It uses the previously
provisioned `packages-416-proof-timeout` tool context while the delivery
compiler context is leased to the containing-unit run. All 12 captured native
tool executable digests equal the delivery installation. The recorded options
include the ordinary 100,000-step portfolio, no inlining or loop unrolling,
and `--debug-save-vcs` to retain the actual prover task.

Main reports one `VC_DIVISION_CHECK` at line 8, column 14. CVC5 proves it in one
reported step and approximately 0.012 seconds. The saved SMT input declares
`read` as a function from abstract private state to an Integer, with its
function guard and declared interval `-10 .. 10`. The query binds `X` to that
result and proves `X /= 0` from the reached `X > 0` branch. There is no equation
identifying the result with the package's private `State`, and no separate
expression-body defining axiom in this submitted task. That is a concrete
observation of this task; the pinned producer-source account separately
explains standard/refined post selection and the refinement mask. One saved
task cannot establish every possible solver context or a universal search
bound.

The package reports four termination witnesses at the original specification
declarations, including the unused Boolean definition, and zero safety proof
diagnostics. No report is suppressed or reclassified here. The complete
invocation reports five successful checks.

An earlier raw producer probe, `20261130T232837-e928a1700f1f`, used `X /= 0`.
GNATprove proved its analogous task, but Silver rejects that program because
its single convex interval cannot use that mixed-sign exclusion to establish
the divisor domain. Its source and successful backend outcome are retained
under `raw-nonmember/`; it is not an admitted-program validation result. The
later `X > 0` fixture supplies the admitted observation. No language rule was
changed to obtain it.

This extends the [earlier producer review](../expression-function-producer/producer-review.md)
and closes its missing Main-task observation. Original source/model/producer
coverage for the full feature and complete native/Lean validation remain
separate requirements.
