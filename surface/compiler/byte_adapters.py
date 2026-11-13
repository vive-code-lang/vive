"""Private Core adapters separating window preflight from provider outcomes."""
from .model import fail


class ByteAdapters:
    def __init__(self, reserved=()):
        self.reserved = set(reserved)
        self.helpers = {}
        self.frames = {}
        self.serial = 0

    def bind(self, plan, tags, token, *, span_window=None):
        key = (plan, tuple(tags), span_window)
        if key in self.helpers:
            return self.helpers[key][0]
        if len(self.helpers) + len(self.frames) >= 128:
            fail('S_LIMIT', 'byte outcome adapter budget exceeds 128', token)
        width = 1 + max(len(plan.success), len(plan.error))
        # Retain inputs and carriers; copy only scalar inputs for the provider.
        slots = len(plan.inputs) + width + len(plan.formals) - len(plan.readonly_inputs)
        if span_window is not None:
            slots += 3  # Retained geometry and one local child descriptor.
        if slots > 256:
            fail('S_LIMIT', 'byte outcome adapter slot budget exceeds 256', token)
        prefix = ('surface_span_outcome' if any(kind == 'span' for _, kind in plan.readonly_types)
                  else 'surface_byte_outcome')
        name = self.reserve_name(prefix)
        self.helpers[key] = (name, token)
        return name

    def reserve_name(self, prefix):
        while True:
            self.serial += 1
            name = f'{prefix}_{self.serial}'
            if name not in self.reserved:
                break
        self.reserved.add(name)
        return name

    def bind_frame(self, procedure, kinds, width, token):
        key = (procedure, tuple(kinds), width)
        if key in self.frames:
            return self.frames[key][0]
        if kinds.count('span') != 1 or any(kind not in ('span', 'word') for kind in kinds):
            fail('S_VIEW', 'Words helper frames require one exact span and copyable word carriers', token)
        if len(self.helpers) + len(self.frames) >= 128:
            fail('S_LIMIT', 'byte outcome adapter budget exceeds 128', token)
        if len(kinds) + width + 3 > 256:
            fail('S_LIMIT', 'Words helper frame slot budget exceeds 256', token)
        name = self.reserve_name('surface_span_frame')
        self.frames[key] = (name, token)
        return name

    def append(self, lines, mapping):
        for (plan, tags, span_window), (name, token) in self.helpers.items():
            part = self.render(name, plan, tags, span_window=span_window)
            self.append_part(lines, mapping, part, token)
        for (procedure, kinds, width), (name, token) in self.frames.items():
            self.append_part(lines, mapping, self.render_frame(name, procedure, kinds, width), token)

    @staticmethod
    def append_part(lines, mapping, part, token):
        if len(lines) + len(part) > 8192:
            fail('S_LIMIT', 'emitted program with byte adapters exceeds 8192 lines', token)
        mapping.extend(dict(core_line=len(lines) + index + 1,
                            line=token.line, column=token.column,
                            **({'source': token.source} if token.source is not None else {}))
                       for index, row in enumerate(part) if row.strip() and row != 'end')
        lines.extend(part)

    @staticmethod
    def render_frame(name, procedure, kinds, width):
        inputs = [f'p{index}' for index in range(len(kinds))]
        carriers = [f'r{index}' for index in range(width)]
        geometry = ['wfirst', 'wcount']
        retained = ' '.join([*inputs, *geometry, *carriers])
        formal = [f'{slot}:{kind}' for slot, kind in zip(inputs, kinds)]
        formal.extend(f'{slot}:word' for slot in [*geometry, *carriers])
        actuals = list(inputs)
        root = kinds.index('span')
        actuals[root] = 'wchild'
        return [f'private proc {name} in {" ".join(formal)} ok {retained} err {retained}',
                '  locals wchild?:span',
                f'  span.open wchild {inputs[root]} wfirst wcount else unopened',
                f'  call {procedure} {" ".join([*actuals, *carriers])} -> selected trapped',
                'selected:', '  drop wchild', '  return ok',
                'trapped:', '  drop wchild', '  return err',
                'unopened:', '  return err', 'end', '']

    @staticmethod
    def render(name, plan, tags, *, span_window=None):
        inputs = {field: f'p{index}' for index, field in enumerate(plan.inputs)}
        explicit_types = dict(plan.readonly_types)
        readonly_types = {field: explicit_types.get(field, 'bytes') for field in plan.readonly_inputs}
        actuals = dict(inputs)
        locals_ = []
        copies = []
        for index, (field, occupancy) in enumerate(zip(plan.formals, plan.occupancy)):
            if field in plan.readonly_inputs:
                continue
            local = f'a{index}'
            actuals[field] = local
            locals_.append(f'{local}{"" if occupancy[0] else "?"}:word')
            if occupancy[0]:
                copies.append(f'  set {local} {inputs[field]}')
        carriers = [f'r{index}' for index in range(1 + max(len(plan.success), len(plan.error)))]
        formal = [f'{slot}:{readonly_types.get(field, "word")}'
                  for field, slot in inputs.items()]
        geometry = ['wfirst', 'wcount'] if span_window is not None else []
        formal.extend(f'{slot}:word' for slot in [*geometry, *carriers])
        retained = ' '.join([*inputs.values(), *geometry, *carriers])
        if span_window is not None:
            locals_.append('wchild?:span')
            actuals[span_window] = 'wchild'
        lines = [f'private proc {name} in {" ".join(formal)} ok {retained} err {retained}']
        if locals_:
            lines.append('  locals ' + ' '.join(locals_))
        if span_window is not None:
            lines.append(f'  span.open wchild {inputs[span_window]} wfirst wcount else unopened')
        lines.extend(copies)
        lines.append(f'  call {plan.procedure} {" ".join(actuals[f] for f in plan.formals)} -> selected refused')
        for variant, label, edge, fields in (('Ok', 'selected', 1, plan.success),
                                              ('Err', 'refused', 2, plan.error)):
            lines.extend([label + ':', f'  set {carriers[0]} {tags.index(variant)}'])
            lines.extend(f'  set {destination} {actuals[field]}'
                         for destination, field in zip(carriers[1:], fields))
            lines.extend(f'  set {destination} 0' for destination in carriers[1 + len(fields):])
            if span_window is not None:
                lines.append('  drop wchild')
            for field, occupancy in zip(plan.formals, plan.occupancy):
                if field in plan.readonly_inputs:
                    continue
                local = actuals[field]
                if occupancy[0] and not occupancy[edge]:
                    lines.append(f'  set {local} 0')
                if occupancy[0] or occupancy[edge]:
                    lines.append(f'  drop {local}')
            # Both ordinary provider outcomes use success. Window preflight
            # refusal stays on the helper's error edge; Fault still unwinds.
            lines.append('  return ok')
        if span_window is not None:
            lines.extend(['unopened:', '  return err'])
        return [*lines, 'end', '']
