# Why source size matters before ordinary SPARK runs out of resources

The [goal](../../../unbounded-programs.md#L3-L12) is to remove Silver's
own byte ceiling within the supported range of the existing tools.
A clear, reproducible failure shared with ordinary SPARK can end a capacity
investigation. First establish whether Silver stops earlier, loses source
identity or misses any checks. The [Oracle](../../../../oracle.md#L9-L19)
requires explicit membership rules, identical sources and automatic proof
for every member. A tool outcome cannot decide membership.

## What the 4,096-byte limit covers

* The [language](../../../../language.md#L142-L150) counts whitespace and
  sums all application files. The [driver](../../../../src/silver.adb#L775-L844)
  rejects excess bytes before proof. [One extra space](../../source-cap-623-20261220/README.md#L17-L36)
  stopped the counter application even though each file still fit.
* [Main.Update](../../main-capacity-689-20261220/README.md#L14-L38) grew
  from 284 to 4,096 bytes by padding. Its addition moved from line 8 to
  67 with 447 Why occurrences in both cases. Four increments in the same
  4,096 bytes gave 747 occurrences. The 4,095-byte and 4,096-byte originals
  differed but shared an ALI checksum, model and object. Preserve the original bytes
  and measure proof work separately.
* Even with a larger input buffer, [procedure matching](../../../../src/silver_library_reports.adb#L1595-L1609)
  and its [raw report model](../../../../src/silver_library_reports.adb#L4078-L4084)
  require the **whole source** to fit 4,096 bytes before matching
  [`Main.Update`](../../main-capacity-689-20261220/replay.py#L69-L80).
  This follows from the source-length test in `Source_Name_Valid`,
  regardless of report size. The driver stops the 4,097-byte case earlier.
* The bound also justifies [341 String and 585 scalar slots](../../../../language.md#L456-L460)
  and [report space for calls](../../../scalar-expression-calls-report-capacity.md#L46-L57).
  [Lean admission](../../../../proof/Silver/PredicateShell.lean#L57-L59)
  checks source length separately from work. Keep [String values and the
  63 operators](../../../../language.md#L2027-L2055) separate too.
  [An isolated proof](../../source-cap-623-20261220/lean/README.md#L29-L49)
  detached the value limit from source length for guarded argument output
  by bounding decoded payloads.

## Where to stop

Compare identical originals, companions, project, switches and environment
where possible. Record any differences and the first failed operation.

1. **Shared exhaustion.** If both routes clearly stop for lack of host
   resources, document the conditions and stop there. [Resource availability](../../../trusted-boundary.md#L888-L896)
   is already an infrastructure assumption. Detected failure prevents publication.
2. **Fixed representation.** In [two minimal SPARK projects](../../segmented-positions-20261220/paired/README.md#L13-L47),
   GPRbuild failed converting a 2 GiB file length before translation.
   Both runs invoked GNATprove directly. These results establish
   neither memory exhaustion nor the first failing size. The reader's
   [4,096-byte alignment](../../main-capacity-689-20261220/discovery/README.md#L108-L124)
   makes earlier live files relevant. Document predictable limits when
   defining a supported domain. For example, the [frontend assumption](../../../trusted-boundary.md#L54-L60)
   currently covers lines and tokens fitting 4,096 source bytes. Extending
   that assumption needs evidence even on hosts with ample RAM.
3. **Identity or proof.** Investigate lost input, changed selection and
   missing checks even after success. A [truncated binder path](../../main-capacity-689-20261220/README.md#L119-L141)
   produced warnings and identical observed executables. Other lookups
   remain open. With sufficient resources, the [pinned proof portfolio](../../../assurance.md#L1746-L1768)
   must still finish for admitted schemas. [One solver exhausted its
   steps and another succeeded](../../source-cap-623-20261220/workload/README.md#L86-L107).
   Failure of the complete portfolio on a valid program remains a defect.
