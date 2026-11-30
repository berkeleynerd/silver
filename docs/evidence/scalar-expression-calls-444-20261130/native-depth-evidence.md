# Native scalar grouping on Linux x86_64

The comparison and repair runs recorded a soft process stack limit of 8,388,608 bytes and an unlimited hard limit. Both invoked `silver check` on complete source files. Inputs and the two probing scripts are in `tmp/named-array-parameters-410/tmp/expression-operators-461-depth`. Managed events and logs are under `.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs/` in the common repository.

| Binary | Managed build | Source evidence | Executable SHA-256 |
| --- | --- | --- | --- |
| Prior parser in `tmp/packages-416-proof-timeout` | `20261129T200811-e3e3ea746996` | Four parser/scalar/profile file digests recorded in the prepared event match `91bc7c0074` | `754354388c8fa64ef8c52b4afaa79a010cb68a2fd3227a94d50f5fe8ad649063` |
| First #461 parser | `20261130T144424-30445580a65b` | Same four prepared-input digests match `94a5724dd6` | Build output was replaced after the comparison. No separate executable digest was retained. |
| Repaired #461 parser | `20261130T145726-709cadec821a` | Same four prepared-input digests match `4164fc9cb6` | `cbe10937973d95d61cedc7729b61724a2c5a4035ce9723cc4b13c54356dbb5ab` |

The four files are `src/silver_scalar_expressions.ads`, `src/silver_scalar_expressions.adb`, `src/silver_scalars.ads` and `src/silver_output_profile.adb`. The previous executable was 3,370,640 bytes and its mtime was 2026-11-29 20:08:21.420 UTC, about 0.37 seconds before the successful build finished. The repaired executable was 3,393,368 bytes.

The comparative probe `20261130T145635-dcdac85ee680` recorded ten outcomes. The prior compiler accepted 500, 1,000, 1,400, 1,700 and 2,004 nested scalar parentheses. The first #461 compiler accepted the four shallower inputs and raised `STORAGE_ERROR` at depth 2,004, on the 4,096-byte source. An earlier probe `20261130T145446-2c428fd60465` selected zero samples because it used the managed tool's working directory. The subsequent probe used the script's directory to locate all five inputs and both executable paths.

The repaired binary accepted all five depths in `20261130T145816-10e7850904f0`. It also accepted mixed outer tails at 1,801 levels, grouped named arithmetic and comments across openings, then rejected an extra closing token, an invalid outer tail and unbalanced input with its normal catalogue rejection. All eleven outcomes matched the prescribed exit codes. The lead's combined 27-test run `20261130T145911-aefaa2826d84` passed with the repaired parser. These are executable observations at the stated depths and stack size. Focused GNATprove checks, Lean correspondence and integrated assurance have their own evidence.
