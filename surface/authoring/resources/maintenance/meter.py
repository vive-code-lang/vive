"""Pure in-memory E05 accounting; no I/O, provider runner or semantic grader."""
from copy import deepcopy

MODEL = 'claude-opus-5-5'
CONDITIONS = ('surface/full', 'core/full', 'surface/focused', 'core/focused')
FIELDS = {'input_tokens': 'inputTokens',
          'cache_creation_input_tokens': 'cacheCreationInputTokens',
          'cache_read_input_tokens': 'cacheReadInputTokens',
          'output_tokens': 'outputTokens'}
NORMAL = dict(zip(FIELDS, ('input', 'cache_create', 'cache_read', 'output')))
ENCODINGS = ('cl100k_base', 'o200k_base')
OUTCOMES = ('submitted', 'provider-error', 'timeout', 'orphan', 'interrupted')


class MeterError(ValueError):
    pass


def need(value, reason):
    if not value:
        raise MeterError(reason)


def natural(value):
    return type(value) is int and value >= 0


def audit(provider):
    """Adapt resource-pilot/provider.py:audit without importing its code.

    Raw provider JSON is retained. Invalid/missing aggregate components normalize
    to None; their other valid components remain a known subtotal, never a total.
    Per-model numbers are an independent check, not additional consumption.
    """
    raw = deepcopy(provider)
    obj = provider if type(provider) is dict else {}
    usage = obj.get('usage', {})
    models = obj.get('modelUsage', {})
    usage = usage if type(usage) is dict else {}
    models = models if type(models) is dict else {}
    values = {NORMAL[k]: usage[k] if natural(usage.get(k)) else None for k in FIELDS}
    top_complete = all(v is not None for v in values.values())
    rows = {}
    for name, value in models.items():
        entry = value if type(value) is dict else {}
        complete = all(natural(entry.get(k)) for k in FIELDS.values())
        rows[name] = dict(complete=complete,
            total=sum(entry[k] for k in FIELDS.values()) if complete else None,
            canonical_model=entry.get('canonicalModel'))
    model_complete = bool(rows) and all(r['complete'] for r in rows.values())
    differences = {}
    if top_complete and model_complete:
        for top, per_model in FIELDS.items():
            actual = sum(value[per_model] for value in models.values())
            if usage[top] != actual:
                differences[top] = dict(top_level=usage[top], per_model_sum=actual)
    single_model = set(rows) == {MODEL} and rows[MODEL]['canonical_model'] == MODEL
    reasons = []
    if not single_model: reasons.append('model-identity')
    if not top_complete: reasons.append('aggregate-usage')
    if not model_complete: reasons.append('per-model-usage')
    if differences: reasons.append('usage-mismatch')
    return dict(requested_model=MODEL, usage=values,
        known_token_subtotal=sum(v for v in values.values() if v is not None),
        top_level_total=sum(values.values()) if top_complete else None,
        per_model_total=sum(v['total'] for v in rows.values()) if model_complete else None,
        accounting_complete=top_complete and model_complete,
        comparable=single_model and top_complete and model_complete and not differences,
        models=rows, differences=differences, reasons=reasons, raw=raw)


def visible_counts(value):
    """Visible-text instruments are separate; never add them to provider usage."""
    obj = value if type(value) is dict else {}
    return dict(raw=deepcopy(value), counts={k: obj[k] if natural(obj.get(k)) else None
                                          for k in ENCODINGS})


class Meter:
    """Trusted-host state, one serial request at a time; returned data are copies.

    begin records intent before launch and counts it against the request budget.
    finish retains the reply/usage even for an operational or metering failure.
    An interrupted pending intent is unknown consumption; it is never refunded.
    There is no automatic resume/unhalt/retry for unknown or mixed accounting.
    """
    def __init__(self, max_requests=3):
        need(type(max_requests) is int and 1 <= max_requests <= 3, 'request-limit')
        self._limit = max_requests
        self._rows = {name: [] for name in CONDITIONS}
        self._halted = None

    def begin(self, condition, request_id):
        need(type(condition) is str and condition in self._rows, 'condition')
        need(type(request_id) is str and 0 < len(request_id) <= 256, 'request-id')
        need(self._halted is None, 'meter-halted')
        attempts = [a for rows in self._rows.values() for a in rows]
        need(not any(a['outcome'] == 'pending' for a in attempts), 'pending-request')
        need(all(a['request_id'] != request_id for a in attempts), 'duplicate-request')
        rows = self._rows[condition]
        need(not any(a['accepted'] for a in rows), 'already-accepted')
        need(len(rows) < self._limit, 'request-cap')
        rows.append(dict(request_id=request_id, outcome='pending', accepted=False,
                         audit=None, visible=visible_counts(None)))
        return self.snapshot()

    def finish(self, condition, request_id, provider, *, outcome='submitted',
               accepted=False, visible=None):
        need(type(condition) is str and condition in self._rows, 'condition')
        need(outcome in OUTCOMES and type(accepted) is bool, 'outcome-or-accepted')
        need(not accepted or outcome == 'submitted', 'failed-request-cannot-accept')
        found = [a for a in self._rows[condition] if a['request_id'] == request_id]
        need(len(found) == 1 and found[0]['outcome'] == 'pending', 'not-pending')
        checked = audit(provider)
        found[0].update(outcome=outcome, accepted=accepted, audit=checked,
                        visible=visible_counts(visible))
        if outcome != 'submitted' or not checked['comparable']:
            self._halted = dict(condition=condition, request_id=request_id,
                reason=outcome if outcome != 'submitted' else 'provider-audit',
                audit_reasons=list(checked['reasons']))
        return self.snapshot()

    def snapshot(self):
        return deepcopy(dict(model=MODEL, max_requests=self._limit,
                             halted=self._halted, conditions=self._rows))

    def summary(self):
        result = {}
        for condition, rows in self._rows.items():
            accepted = any(a['accepted'] for a in rows)
            pending = any(a['outcome'] == 'pending' for a in rows)
            complete = bool(rows) and not pending and all(a['audit']['comparable'] for a in rows)
            known = sum(a['audit']['known_token_subtotal'] for a in rows if a['audit'] is not None)
            total = sum(a['audit']['top_level_total'] for a in rows) if complete else None
            state = ('not-started' if not rows else 'pending' if pending else
                     'accepted' if accepted else 'stopped' if self._halted is not None else
                     'exhausted' if len(rows) == self._limit else 'retryable')
            visible = {k: dict(known_tokens=sum(a['visible']['counts'][k] for a in rows
                                    if a['visible']['counts'][k] is not None),
                               complete=bool(rows) and not pending and all(
                                    a['visible']['counts'][k] is not None for a in rows))
                       for k in ENCODINGS}
            result[condition] = dict(state=state, requests=len(rows), accepted=accepted,
                usage_complete=complete, known_provider_token_subtotal=known,
                provider_tokens=total,
                tokens_per_accepted_task=total if accepted and complete else None,
                visible=visible)
        ready = self._halted is None and all(
            row['accepted'] and row['usage_complete'] for row in result.values())
        def ratio(numerator, denominator):
            n, d = result[numerator]['provider_tokens'], result[denominator]['provider_tokens']
            return dict(numerator=n, denominator=d) if ready and d > 0 else None
        return dict(model=MODEL, conditions=deepcopy(result), halted=deepcopy(self._halted),
            comparison_ready=ready, requests=sum(len(rows) for rows in self._rows.values()),
            ratios=dict(full_Surface_over_Core=ratio('surface/full', 'core/full'),
                focused_Surface_over_Core=ratio('surface/focused', 'core/focused'),
                Surface_focused_over_full=ratio('surface/focused', 'surface/full'),
                Core_focused_over_full=ratio('core/focused', 'core/full')),
            limits='Provider-reported usage only; no provenance, semantic acceptance, cache-cold, billing or whole-agent guarantee. Visible counts are never added to provider totals.')
