# Settings for LLM-chosen assertion orders

All files are copies of `default/automizer/svcomp-Reach-32bit-Automizer_Default.epf` (sequential CEGAR loop,
refinement strategy CAMEL) with these additions:

| File | Modulation sequence | Oracle |
|---|---|---|
| `…_AOLog.epf` | default (round robin over 6 orders) | none; only the assertion order log |
| `…_LLM-Pick.epf` | `NOT_INCREMENTALLY, LLM_PICK_EXISTING...` | `REPLAY_FILE` |
| `…_LLM-Letter.epf` | `NOT_INCREMENTALLY, LLM_LETTER_ORDER...` | `REPLAY_FILE` |
| `…_LLM-Conjunct.epf` | `NOT_INCREMENTALLY, LLM_CONJUNCT_ORDER...` | `REPLAY_FILE` |
| `…_LLM-Random.epf` | `NOT_INCREMENTALLY, LLM_LETTER_ORDER, LLM_PICK_EXISTING, LLM_CONJUNCT_ORDER` | `RANDOM` (soundness stress test) |

The k-th sighting of a path program uses entry k of the sequence; with a trailing `...` the last entry is used for
all later sightings, otherwise the sequence starts over.

The log goes to `assertorder-log.jsonl` and recorded answers are read from `assertorder-answers.jsonl`, both
relative to the working directory. Without recorded answers, every LLM order falls back to `NOT_INCREMENTALLY`.
To ask an LLM (and record its answers), switch the oracle to the external process, e.g. on the command line:

```
--traceabstraction.assertion.order.oracle EXTERNAL_PROCESS
--traceabstraction.assertion.order.oracle.command "python3 /path/to/oracle_client.py"
```

The request/answer protocol is documented in `TraceAbstraction/.../tracehandling/assertorder/OracleJson.java`.
