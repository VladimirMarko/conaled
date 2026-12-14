# Replaying experiments

Use the [regression inventory](regression-suites.md) for maintained checks.
Recorded paths and host names in measurements describe the original run.
Keep new results separate when the target machine changes.

Some experiment scripts preserve a particular run's environment. Before
replaying them, provision their inputs and adapt paths in an isolated copy.
For example, [Felix comparison](../experiments/felix-caller-comparison/felix/run.py)
uses an external Felix checkout and temporary inputs,
[trial provisioning](../experiments/interpretation-assistance/trial/setup/provision.py)
uses a specific checkout and its Lake packages, and
[checkpoint 135](../experiments/relative-graph/checkpoint-135/validate-checkpoint.py)
needs external supervision state. A clone alone cannot reproduce those runs.
