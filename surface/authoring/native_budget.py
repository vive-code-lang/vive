# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Per-call ceilings for counters returned by native test observers."""


class BudgetExceeded(ValueError):
    pass


def check_budget(case, measured, limits):
    """Require every budgeted counter. Never substitute zero for a missing hook."""
    for metric, limit in limits.items():
        if type(limit) is not int or limit < 0:
            raise ValueError(f'{case}: invalid {metric} ceiling {limit!r}')
        actual = measured.get(metric)
        if type(actual) is not int or actual < 0:
            raise ValueError(f'{case}: {metric} unavailable ({actual!r})')
        if actual > limit:
            raise BudgetExceeded(f'{case}: {metric} over budget: observed {actual}, ceiling {limit}')
