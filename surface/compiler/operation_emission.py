"""Render a checked operation boundary and map emitted Core back to Surface."""

def private_header(target, boundary, slots):
    def formal(field):
        anchor = '@' + slots[field.anchor] if field.anchor else ''
        return slots[field.name] + ('' if field.entry else '?') + ':' + field.core_type + anchor

    inputs = ' '.join(map(formal, boundary.formals))
    ok, err = (' '.join(slots[name] for name in boundary.roles(edge)) for edge in ('ok', 'err'))
    return f'private proc {target} in {inputs} ok {ok} err {err}'


def emit_mapped(render, plan, entry, import_path, locate):
    origins = {}
    body = render(plan, entry, origins=origins)
    prefix = 'import ' + import_path + '\n\n'
    offset = prefix.count('\n')
    rows = []
    for line, path in origins.items():
        token = locate(path)
        row = dict(core_line=line + offset, line=token.line, column=token.column)
        if token.source:
            row['source'] = token.source
        rows.append(row)
    return prefix + body, rows
