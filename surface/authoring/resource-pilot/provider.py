"""Audit declared model identity and both provider accounting views."""

MODEL = 'claude-opus-5-5'
FIELDS = {'input_tokens': 'inputTokens',
          'cache_creation_input_tokens': 'cacheCreationInputTokens',
          'cache_read_input_tokens': 'cacheReadInputTokens',
          'output_tokens': 'outputTokens'}


def audit(provider):
    usage, models = provider.get('usage', {}), provider.get('modelUsage', {})
    if not isinstance(usage, dict): usage = {}
    if not isinstance(models, dict): models = {}
    top_complete = all(type(usage.get(k)) is int and usage[k] >= 0 for k in FIELDS)
    rows = {}
    for name, value in models.items():
        if not isinstance(value, dict):
            rows[name] = dict(complete=False, total=None, canonical_model=None)
            continue
        complete = all(type(value.get(k)) is int and value[k] >= 0 for k in FIELDS.values())
        rows[name] = dict(complete=complete,
            total=sum(value[k] for k in FIELDS.values()) if complete else None,
            canonical_model=value.get('canonicalModel'))
    model_complete = bool(rows) and all(v['complete'] for v in rows.values())
    differences = {}
    if top_complete and model_complete:
        for top, per_model in FIELDS.items():
            actual = sum(value[per_model] for value in models.values())
            if usage[top] != actual:
                differences[top] = dict(top_level=usage[top], per_model_sum=actual)
    single_model = (set(rows) == {MODEL} and rows[MODEL]['canonical_model'] == MODEL)
    return dict(requested_model=MODEL, models=rows, single_requested_model=single_model,
        top_level_total=sum(usage[k] for k in FIELDS) if top_complete else None,
        per_model_total=sum(v['total'] for v in rows.values()) if model_complete else None,
        accounting_complete=top_complete and model_complete, differences=differences,
        comparable=single_model and top_complete and model_complete and not differences)
