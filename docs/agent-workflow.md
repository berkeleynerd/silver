# Agent configuration and reporting

The owner approved portable model guidance, aligned host settings and concise
outcome monitoring on 2026-10-18, **erring on the side of more intelligence**.
The [project policy](../AGENTS.md#models-effort-and-delegation) defines the
workload choices and applies even when an agent has no matching global policy.
Personal global guidance can carry the same principles across repositories.
The owner asked on 2026-12-12 to keep each family on its latest available
version. Use the live client catalog and check support for the required effort
before delegating. Version numbers move independently across families.

The owner's 2026-11-08 clarification assigns new proof/contract design, source
correspondence, uncertain proof diagnosis, proof-memory strategy, cross-system
proof integration and critical proof review to Astra Max.
Established implementation stays Sol Extra High. Routine monitoring and evidence
collection stay Sol High. Reserve Ultra for a named unresolved problem with
useful parallel investigations. Apply the
[complete-helper-contract checks](../development.md#proof-loop-and-validation)
before an expensive integrated run. Tool execution time alone does not call for
a stronger monitoring agent or restarting a productive run.

## Host defaults and profiles

Store client settings in the host's Codex home. Keep them out of the Silver
proof toolchain and `scripts/`. Preserve unrelated provider, credentials,
permission and environment settings. For an unclassified task, select Astra
Extra High. Use explicit profiles for established or routine work.

This example shows the portable `config.toml` baseline. The current Silver host
already selects Astra Max for the lead. Keep that stronger setting. The
optional agent defaults below apply to otherwise unspecified assignments.

```toml
model = "gpt-6.3-astra"
model_reasoning_effort = "xhigh"
plan_mode_reasoning_effort = "xhigh"

[agents]
default_subagent_model = "gpt-6.3-astra"
default_subagent_reasoning_effort = "xhigh"
max_concurrent_threads_per_session = 3
```

The last setting permits three subagents plus the lead. It matches this
session's four total slots; it is a host setting, not a universal project limit.
It does not reserve native proof workers or cap process memory. Read the managed
run summary and use `--jobs N` or `--workers N` for actual validation. Preserve
one writer per resolved workspace and account for dense jobs' combined memory
requirements. The current host allocation is eight CPUs; the pre-reboot
sandbox's raw count of 22 does not enlarge it. All GNATprove/build/Lean workers
and Lean process threads must fit the smaller effective allocation and managed
share. Enforce that ceiling through an OS cpuset or affinity covering existing
threads and descendants, with guest CPU IDs selected from the allowed mask.
When explicit proof-command counts are needed to impose this ceiling, use
`--resource-reason "host's eight-CPU allocation"`. Report an unchangeable live
launch flag separately from the enforced mask. After reboot, verify eight-CPU
detection and cpuset consistency before resuming and record the result.
`--task` labels work; use `--reason` where the existing runner
workflow requires a rationale. Model usage limits are separate resource limits:
retain completed evidence and report interrupted work, without treating an
unavailable agent as a proof failure or silently selecting a weaker model.

Store named profiles beside `config.toml` as `<name>.config.toml`.

| Profile | Model | Model and Plan effort | Intended use |
| --- | --- | --- | --- |
| `proof` | `gpt-6.3-astra` | `max` | New proof/contract design, source correspondence, uncertain proof diagnosis, memory strategy, proof integration and critical proof review |
| `implementation` | `gpt-6.2-sol` | `xhigh` | Established implementation, debugging, proof or checkable extraction |
| `routine` | `gpt-6.2-sol` | `high` | Routine implementation, documentation, monitoring, evidence collection and coordination |

Set `model`, `model_reasoning_effort` and `plan_mode_reasoning_effort` in
each profile. Launch an established implementation task with
`codex --profile implementation`. For each subagent, choose its own model and
effort using the [role table](../AGENTS.md#models-effort-and-delegation).
Specifying a model alone can give the worker the model's default effort.

Full-history forks in this harness inherit the parent model and effort. For
a different assignment, pass `fork_turns="none"` with both overrides and a
self-contained brief. A critical proof reviewer currently needs
`model="gpt-6.3-astra"` and `reasoning_effort="max"`. Routine monitoring uses
`model="gpt-6.2-sol"` and `reasoning_effort="high"`.

When the catalog changes, check the latest release in each family and update
the policy, these examples, and any installed profiles or custom roles that
pin the older version. Preserve the role's effort. If a required setting is
unavailable, report the limitation before substituting another setting.
Verify each profile file and its three fields before checking that Codex can
load it with `codex --profile NAME mcp list --json`. This command can succeed
even if the profile file is missing. Keep productive proof runs in place
during a model refresh.

Custom role files are optional. They must follow the same policy and ownership
rules. Project `.codex/` configuration requires a trusted checkout, and role
instructions do not supply an independent permission boundary. Host defaults,
profiles, explicit launch choices and runtime overrides are distinct: validate
the installed client's parsing and effective values before reporting what is
active. Editing a file does not change the current lead's settings by itself.

## Review and round records

Use the existing task record, rather than a new report for every action:

| Round/work | Actual or selected model/effort | Intended result | Result and review rework | Available time/token/cost evidence |
| --- | --- | --- | --- | --- |
| Named phase | Identify which settings were confirmed | Concrete obligation or behavior | Integrated result and remaining gap | Measured scope; unavailable values explicitly labelled |

The [development workflow](../development.md#goal-and-review-bookkeeping)
requires these fields in substantive round records and model/effort information
in new reviews. Evaluate progress by resolved obligations, completed behavior,
reviewed integration and reduced uncertainty. Native tool time alone is not
whole-team cost, and an agent count or document count is not a success measure.
When a child receives a focused brief, include the governing requirements and
relevant decision/evidence excerpts; widen its reading when those are insufficient.

Model selection and configuration references checked on 2026-12-12

- [GPT-6.3 Astra](https://learn.chatgpt.com/docs/whats-new/gpt-63-astra)
- [GPT-6.2 Sol](https://learn.chatgpt.com/docs/whats-new/gpt-62-astra-sol)
- [Configuration, effort and profile files](https://learn.chatgpt.com/docs/config-file/config-reference)
- [Subagent models, effort and inheritance](https://learn.chatgpt.com/docs/agent-configuration/subagents)
- [Global and project instruction discovery](https://learn.chatgpt.com/docs/agent-configuration/agents-md)
