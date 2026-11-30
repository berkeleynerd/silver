The fan-out is still running in the background (workflow run `wf_ed490e64-54b`, task `w02pgozrl`: four `planning-reviewer` specialists on `claude-fable-5-2` at max effort, behind one barrier). This is a status note, not the review.

No specialist report has reached me yet, so nothing below is consolidated and no G-row disposition is final.

While waiting I did my own read-only pass over `language.md`, the catalogue, the inventory, `docs/planning.md`, the roadmap and the main umbrella issue bodies (#11, #12, #395, #33, #92, #93, #417–#422). Lead-side points I will reconcile against the specialists:

- **G30 (precedence)** is not a pure parser task. Ada RM 4.5(13) lets a compiler reassociate same-precedence operator chains, and SPARK RM 16.1 assumes it does not. Mixed-precedence forms are unaffected; same-level chains such as `A + B + C` need an owner decision.
- **G02 (initializers reading formals)** is already delivered for package routines; a repository test reads captured state in a local initializer. The gap is Main-local only.
- **G19 with G20**: SPARK RM §7.7 rule 10 requires `pragma Elaborate_All` for cross-unit elaboration-time calls, which the Oracle's single-pragma rule forbids.
- **The 22/32 split** depends on how mixed function/procedure rows and #395-adjacent rows are classed. I can reproduce 22 exactly, but a looser rule gives about 12 and a stricter one gives 45 or more.
- **Likely omissions from the 54**:
  - String `'Length`/`'First`/`'Last`/`'Range` as Integer atoms and loop ranges.
  - Subtype attributes, and subtype marks as loop or index ranges.
  - Predefined `Natural`/`Positive`.
  - Input-only procedures, which the inventory lists only as a broader row.

I am yielding here so the workflow's completion notification can be delivered. When it arrives I will check each of the four results for success and coverage, re-run only a failed reviewer via the run ID if needed, and then write the single consolidated report.
