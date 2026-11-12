# Reviewed informed assignment probe

This is a post-review diagnostic adoption, not an original blind case or a
newly implemented guarantee. The original proposed method expected S_INFERENCE
for an unused parameter assigned make(0,true). Exact pre-review harness bytes
are preserved in the saved qualification payload as
assignment-proposal-before-review.py.txt (pending the next evidence batch); the
[probe Source](assignment-only-proposal.vive) remains beside this review. Root retains the actual forecast
failure separately.

Root review identified an existing earlier guard: assigning a Result to a
binding whose entry type remains unknown is rejected as S_TYPE, with message
"cannot assign a Result to a scalar binding". No entry fact is inferred. The
proposed later unconstrained-input stage is therefore not reached. Changing
implementation traversal merely to obtain S_INFERENCE would perturb a valid
existing refusal.

The separately named reviewed regression now requires that exact earlier
S_TYPE/message. Its positive still reuses the known anchored pass parameter
mutation/snapshot and both emitters. The original S_INFERENCE forecast is
retained here and in the saved harness rather than presented as confirmed.

Original ten refusal cases, thirteen observations, status/typed-local informed
values and all original Sources remain unchanged. No production fix was needed
solely for this forecast. No compiler implementation was read or executed here;
only the corrected harness AST was checked.
