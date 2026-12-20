# Where original source positions go

**#684 · 2026-12-20 · Linux x86_64 · source inspection**

For a 2³¹-byte Main, the first unrepresentable value in each inspected
reader is the file length converted to [32-bit Integer](../../../trusted-boundary.md#L1007).
GPRbuild can fail there before either frontend runs.
Even a reader that fills small windows would have to replace
the shared position used by the scanner, generated syntax tree and
consumers below. None of the public alternatives inspected supplies
that change. This is a source argument, conditional on [release
correspondence](../../../research/unbounded-frontend-lifetimes.md#reproducible-scope-and-premises).
The installed-tool controls are separate evidence.

## GPRbuild can stop first

The [16.1 GNATprove recipe](https://github.com/alire-project/GNAT-FSF-builds/blob/0334dd54a2c479faa3dfad47a911373581b11739/specs/spark2014.anod#L226-L228)
installs GPRbuild under `libexec/spark`. Its [build recipe](https://github.com/alire-project/GNAT-FSF-builds/blob/0334dd54a2c479faa3dfad47a911373581b11739/specs/gprbuild.anod#L12-L28)
names the floating 26.2 branch. At [f5ba69349b](https://github.com/AdaCore/gprbuild/tree/f5ba69349b7f6d2ef29207e72d7d8e74cad7e7ae/gpr/src)
the six GPR files in [the inventory](pins.json) match the [earlier snapshot](https://github.com/AdaCore/gprbuild/tree/bdfb879cf03643ec8e48a09ce07b08c4a6ff0263/gpr/src)
byte for byte. The installed backtraces agree with both paths below.
The exact build commit remains unknown.

In a fresh project without a source-info file, `gpr-nmsc.adb:9103–9115`
loads naming exceptions and finds sources before checking object files.

* Default naming reaches `Check_Object_Files` for a compilable Main body
  with no matching spec. It calls `Sinput.Load_File` at line 8983
  to check for a subunit (8956–8989).
* [Silver's indexed Main](../../../../src/silver.adb#L244-L264)
  bypasses the [GPR2 discovery scan](../../../research/cr-comment-gpr2.md#same-source-project-candidates).
  In classic GPR, `gpr-nmsc.adb:4851–4857,4892–4921,8691–8703`
  records the body and index as a naming exception. `Check_File`
  already calls `Sinput.Load_File` at line 8010 for an implementation
  with unit metadata (7986–8015,8622–8631). No index test skips it.

`gpr-sinput.adb:421–455` reuses a known path or aligns a new source
start. Line **473** converts the file length to `Integer`. The 2³¹-byte
case fails before forming the end pointer or allocating the buffer
(478–506). Only then could the scanner look for `separate` (694–724).
GPR has its own signed 32-bit source position and 4,096-byte block
index (`gpr.ads:71,95`, `gpr-osint.ads:72`, `gpr-sinput.adb:645–658`).
The installed 2³¹-byte controls show the caller moving from line 8983
to 8010 in both the data representation and Global generation attempts.
Both fail at the same line 473 before GNAT2Why executes.

A source-info file can skip this discovery branch. That alone leaves
another load. For a queued source, `src/gprbuild-compile.adb:3615–3623`
calls `Initialize_Source_Record`. With fresh unit metadata for Main
and no spec, `gpr-util.adb:2039–2053,2339–2368` checks for a subunit
through `Sinput.Load_File` again. This alternative was inspected in
source only. The compiler and proof readers would still be required.

## Both products load the file

Line references use [GCC 16.1.0](https://github.com/gcc-mirror/gcc/tree/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada)
under `gcc/ada` and the [SPARK snapshot](https://github.com/AdaCore/spark2014/tree/42554fc241fcd1fdf08d3a2feccb3f86912acbc0)
under `src` unless otherwise specified.

1. The [GNATprove recipe](https://github.com/alire-project/GNAT-FSF-builds/blob/0334dd54a2c479faa3dfad47a911373581b11739/specs/spark2014.anod#L172-L174)
   copies GCC's Ada tree. SPARK's `gnat2why/Makefile:52–71` copies
   `gnat1drv.adb` and regenerates the node interfaces. The two projects
   `gnat2why/gnat2why.gpr:1–18` and `gnat2why/gnat2why_gnat.gpr:6–11,39–48`
   select this driver, the frontend and a different backend.
   `gnatprove/gnatprove.adb:185–217,383–422,582–601,657–663` can
   run GCC for data representation before invoking GNAT2Why for
   effects and analysis. A failure in that first step says nothing
   about execution of GNAT2Why. Supplying target data with `-gnateT`
   can skip it but leaves both GNAT2Why stages. `why/back_end.adb:46–76,158–184`
   enables ALI output for effects and disables it for flow/proof.
   Installing another native compiler leaves this reader in place.
2. GCC's `gnat1drv.adb:1167,1535` calls the frontend before either
   backend. `frontend.adb:128,312–318` loads Main before scanning and
   parsing. `lib-load.adb:332,738` reaches `Load_Source_File` for Main
   and dependencies. `sinput-l.adb:412–418,532–547,682–703,733–738`
   aligns a fresh range and reads the physical source **before**
   preprocessing. Even the preprocessed buffer uses the same index type.
3. `osint.ads:36,438–462` specifies the complete buffer with EOF.
   `libgnat/s-os_lib.ads:370–378` has a descriptor-based `File_Length`
   returning `Long_Integer` and a separate `File_Length64`.
   `osint.adb:2634–2637,2709–2736` converts the former to `Integer`,
   adds the length to the start, allocates an inclusive array, reads
   into that array and writes EOF. Both the requested and returned
   byte counts are `Integer` (`libgnat/s-os_lib.ads:591–596`).
   Repeated reads still share one allocation.
   `types.ads:53–56,148–150,190–203,223–231,240–266`
   gives `Source_Ptr` four negative sentinels and positions 0 through
   2³¹−1. Even at start zero the required EOF would be 2³¹. The build flags
   `-gnatpg` and `-gnatpn` (GCC `gcc-interface/Make-lang.in:46`, SPARK
   project above) preclude inferring a particular exception from source.

## What must still agree after a refill

| Path | How it uses the original position |
| --- | --- |
| Token and syntax tree | `scng.adb:228–232,1330–1381,1716–1746` indexes and looks ahead in the buffer. A window end can occur inside a word or comment. A trailing comment without a line break ends at unit EOF. `scans.ads:374–381` holds `Token_Ptr` as `Source_Ptr`. The null statement itself goes through `par-ch5.adb:1082–1090` and `atree.adb:1918–1926` to `Set_Sloc`. The root field in `gen_il-gen-gen_nodes.adb:55–57` has **32 bits** in `gen_il-gen.adb:992–1012`. |
| Instance and diagnostic | `sinput-l.adb:97–108,139–163,231–251` gives the copy new aligned bounds over shared text and shifts its node positions. `sinput.adb:86–87,603,754–776,851–864` indexes one table by `Int (S) / 4096` and recovers template positions by displacement. Preserve the instance chain too. `errout.adb:1503–1513` stores spans, file, physical line and column. `types.ads:165–182` limits physical and logical lines to 2³¹−1 and columns to 32,767. `sinput.adb:431–549` rescans the line for tabs and searches adjusted line starts. |
| Native ALI | `lib-writ.adb:1524–1555,1618–1620` emits dependency names, stamps and checksums, then optional cross-references. The checksum intentionally omits comments and layout (`sinput.ads:343–359`). Changing an ordinary comment byte can preserve it. `lib-xref.adb:2385–2387,2698–2711` writes logical line and column through `Int`. `ali.adb:3289,3362–3376` reads the checksum and stops at the X section. Cross-references alone cannot establish original-byte identity. |
| Native code generation | `back_end.adb:80–86,123–130,156–174` exports node slots and a `Nat` last logical line. `types.h:45–49,114–137` represents source positions as C `int`. `gcc-interface/trans.cc:346–362,11006–11034` builds file maps and converts a source position via file, logical line and column. GCC's 64-bit `location_t` comes **after** this conversion. At sufficient scale the map can omit columns or clamp locations (`libcpp/include/line-map.h:295–324`, `libcpp/line-map.cc:1055–1073` from the GCC root). |
| GNAT2Why ALI | `why/gnat2why-driver.adb:825–827,857–876` generates effects, then in the other phase registers entities and resolves effects from ALIs. `flow/flow_generated_globals-phase_1-write.adb:36–88` serializes GG entity references as names and collection lengths as `Int`. GCC `sem_util.adb:30080–30193` constructs `Unique_Name` using scopes and homonyms. `flow/flow_generated_globals-phase_2-read.adb:99–162` reads names and `Natural` counts. This join identifies entities, leaving source occurrences to be distinguished separately. |
| Why translation | `why/why-gen-expr.adb:682–707,4272–4283,5347–5356` registers a verification condition and labels it by ID, kind and location. `spark/spark_util.adb:5944–6004` converts physical line and column to `Positive` and follows instantiation or inlining links. The separate `Source_Ptr` JSON field in `why/xgen/why-atree-to_json.adb-tmpl:68–81` retains only file and physical line for a real location. Two checks on one line need more than that field. |
| Proof reports | `flow/flow_error_messages.adb:851–855,872–887,1005` separates message and check locations. `utils/errout_wrapper.adb:76–90,134–155` emits logical `line`, `col` and, when present, `check_line`, `check_col` through `Positive`. Entity `sloc` uses physical line and `column` (`spark/spark_util.adb:1925–1951`, `common/assumption_types.adb:282–298`). `why/gnat2why-driver.adb:351–383` writes the unit report. Without source-reference pragmas, logical and physical lines coincide (`sinput.adb:482–496`). |

Two further boundaries matter separately.

* A search for the last line among 2³⁰ lines eventually has both lower
  and upper indices at 2³⁰. Their sum in `sinput.adb:532` is 2³¹
  before division. Recheck intermediate arithmetic and [line-table
  growth](../../../research/unbounded-source-capacity.md#tables-have-several-distinct-budgets)
  even with wider positions. No exact native failure point follows.
* In Silver at `43f73d967e`, [projected](../../../../src/silver_library_reports.adb#L1330-L1366)
  and [raw ghost](../../../../src/silver_library_reports.adb#L3971-L3976)
  coordinate decoding both return zero for six digits. Thus 99,999
  survives and 100,000 loses its line identity. [Position_At](../../../../src/silver_application_report_metadata.adb#L5-L38)
  rejects zero. This breaks a required [exact protected
  site](../../../../src/silver_library_reports.adb#L2536-L2552) even
  with perfect upstream output and enlarged source storage. Some
  branches only check positive decimal text. This predicts neither
  universal rejection at six digits nor a defect on currently admitted
  4,096-byte inputs.

## Public alternatives checked

[Exact commits, file hashes and index inventory](pins.json) cover the
December 20 inspection.

* The untruncated stable Alire index at `592206db0c` adds
  `gnat_native 16.2.0-pre0` (macOS origins only) and `gnatprove 16.2.0`
  (including Linux). Its [proof recipe](https://github.com/alire-project/GNAT-FSF-builds/blob/1418546910de9740eea6d3aa7fd5fad511bcc2d5/specs/spark2014.anod#L79-L96)
  selects GCC 16.2.0 and floating SPARK sources, then copies the
  frontend at lines 172–174. The four files `types.ads`, `osint.adb`,
  `sinput-l.adb` and `sinput.adb` match 16.1 byte for byte in GCC 16.2.0,
  releases/gcc-16 and the [Darwin preview branch](https://github.com/alire-project/GNAT-FSF-builds/blob/5ea8914ccbd9984e7d4f47715f053907f31573c5/specs/gcc.anod#L19-L27).
* GCC master retains the conversions at the same reader lines. GNAT LLVM
  still [imports GCC's frontend](https://github.com/AdaCore/gnat-llvm/blob/b471f14743e7ffb1348db4d3fd0e1e85f521420e/README.md#L28-L39).
  SPARK master retains `gnat_src`, `Source_Ptr` labels and the JSON
  projection. The historical SPARK snapshot matches the current
  `adacore/gcc-fsf-16` head. The short recipe branch `fsf-16` returned
  HTTP 422 on the commit lookup. Neither fact identifies the source
  commit in a released binary.
* Separate processes still have to parse an oversized Main. Filtering
  proof messages by line (`flow/flow_error_messages.adb:892–898`)
  happens after loading. Preprocessing outside the
  frontend to shorten the source invalidates the [original-source
  comparison](../../../assurance.md#source-identity-and-automatic-program-verification).
  A different backend or fixed wider integer leaves a finite boundary.
  Reopen the test for a maintained pair that preserves distinct original
  positions and occurrences through both frontends. Any Silver-owned
  implementation still requires verified SPARK and correspondence to
  the same original units under the [Oracle](../../../../oracle.md). No claim covers
  private builds, unmerged patches or all possible implementations.

## Replay

Run `python3 verify.py` here for existing GCC and SPARK archive checks,
the recorded digest comparisons and Silver coordinate guards.
`python3 verify.py --fetch` additionally rechecks all 50 public files by
immutable commit and the 3,764-entry GitHub tree. Both passed on Linux
under `taskset -c 4,5`. The checks establish source identities and
selected line contents. The call paths above are manual source analysis.
No compiler, solver, macOS run, binary reconstruction or tool change
forms part of this trace.
