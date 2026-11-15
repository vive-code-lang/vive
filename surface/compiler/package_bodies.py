"""Type-check Surface package definitions and emit native Core calls at shared signatures."""
from dataclasses import replace
from functools import partial

from . import owned_values
from .byte_adapters import ByteAdapters
from .checking import Checked
from .model import HostType, RecordType, ResultType, SumType, Token, fail
from .package_contracts import type_from
from .parser import Parser
from .pattern_bindings import nodes
from .profiles import DEFAULT_SOURCE_PROFILE
from .readonly_views import SpanWindow
from .scalar_task_values import TaskWorkers
from .shared import ProcedureEmitter


class Declarations:
    def __init__(self, contract, path, source, scope, parsed=None):
        self.module = contract.name
        if parsed is None:
            p = Parser(source, allow_imports=True, source_name=path, experimental_byte_views=True,
                       implementations=contract.functions)
            p.record_syntax = True
            name, _, self.functions = p.parse()
        else:
            p = parsed
            name, _, self.functions = p.parsed_module
        if name != contract.name:
            fail('S_MODULE', f'expected module {contract.name}', p.tokens[1])
        self.defined = {n for n,f in self.functions.items() if f.body is not None}
        self.domains, self.sums, self.records, self.resources = {}, {}, {}, {}
        self.tokens, self.declaration_tokens, self.sum_tokens = p.tokens, p.declaration_tokens.copy(), {}
        self.core_projection_groups = p.core_projection_groups
        self.public = set(p.public)
        self.imports = p.imports
        self.package_calls = {}
        tok = lambda text: Token(text, 1, 1, path)
        seen = set()

        def identify(module, spelling):
            if isinstance(spelling, ResultType):
                return ResultType(identify(module, spelling.ok), identify(module, spelling.err))
            if not isinstance(spelling, str) or spelling in ('Bool', 'Bytes', 'Words'):
                return spelling
            owner, name = module.resolve_type(spelling)
            # An import alias belongs to its source file. The type belongs to
            # its declaration even when it arrives through another signature.
            key = name if owner is contract else f'{owner.package}/{owner.name}.{name}'
            if key in seen:
                return key
            seen.add(key)
            self.declaration_tokens.setdefault(key, tok(key))
            if name in owner.public_types:
                self.public.add(key)
            kind, data = owner.types[name]
            if kind == 'domain':
                self.domains[key] = tuple(data)
            elif kind == 'record':
                self.records[key] = RecordType(key, tuple(
                    (field, identify(owner, type_from(t))) for field, t in data))
            elif kind == 'sum':
                self.sums[key] = SumType(key, tuple(
                    (tag, tuple(identify(owner, type_from(t)) for t in fields)) for tag, fields in data))
                self.sum_tokens[key] = tok(key)
            else:
                self.resources[key] = tok(data) if data else None
            return key

        def signature(fn, owner):
            fn.result = identify(owner, fn.result)
            fn.annotations = {n: identify(owner, t) for n, t in fn.annotations.items()}
            fn.params = [(n, replace(t, text=str(fn.annotations[n.text])) if t is not None else None)
                         for n, t in fn.params]

        def include(m, prefix):
            for name in m.types if m is contract else m.public_types:
                identify(m, name)
            for n, f in m.functions.items():
                if prefix and not f.public:
                    continue
                key = prefix+n
                self.package_calls[key] = f
                if key in self.functions:
                    continue
                fn = f.function(tok(key))
                signature(fn, m)
                self.functions[key] = fn
                self.declaration_tokens[key] = fn.token
        for fn in self.functions.values():
            signature(fn, contract)
            for node in nodes(fn.body):
                if node.kind == 'bind' and node.value is not None:
                    node.value = identify(contract, node.value)
                elif node.kind == 'call' and '.' in node.value:
                    alias, name = node.value.rsplit('.', 1)
                    owner = scope.get(contract.imports.get(alias))
                    if owner is not None and name in owner.types:
                        node.value = identify(contract, node.value)
        include(contract,'')
        for module,alias in p.imports:
            if module.text not in scope:
                fail('S_IMPORT', f'unknown imported module {module.text}', module)
            include(scope[module.text],alias.text+'.')

    def parse(self):
        return self.module, self.domains, self.functions


class PackageEmitter(ProcedureEmitter):
    def guard_return(self, expression, value, token):
        if expression.kind == 'call' and expression.value in self.checked.package_calls:
            return
        super().guard_return(expression, value, token)

    def match_edges(self, expression, env, token):
        binding = self.checked.package_calls.get(expression.value) if expression.kind == 'call' else None
        if binding is None or binding.exits is None:
            return super().match_edges(expression, env, token)
        labels = {tag: self.label() for tag, _ in expression.type.root().name.variants()}
        actuals, arguments = self.call_actuals(expression, env)
        payloads = self.invoke(expression, (), actuals, arguments, labels)
        return labels, self.label(), payloads

    def invoke(self, node, result, actuals, arguments, labels=None):
        binding = self.checked.package_calls.get(node.value)
        if binding is None:
            return super().invoke(node, result, actuals, arguments)
        fn = self.checked.functions[node.value]
        # Actuals have been evaluated at their checked Surface type. A raw
        # Core or host caller proves or checks its own inputs at its boundary.
        taken = self.taken_owner(fn, arguments)
        failure = self.owner_traps[taken[0]][1] if taken else self.trap
        outputs = result if isinstance(result,tuple) else (result,)
        ins, outs, edges = binding.layout
        places = {s.name:self.output_word(node.token) if s.type == 'word' else self.slot(s.type) for s in outs}
        good, bad = self.label(), self.label()
        done = self.label() if labels is None else None
        target = binding.symbol
        windows = [a for a in actuals if isinstance(a,SpanWindow)]
        if windows:
            if binding.exits:
                fail('S_VIEW','a split-exit call needs a whole word span',node.token)
            kinds = tuple(s.type for s in ins)
            target = self.byte_adapters.bind_frame(target,kinds,len(outs),node.token)
            actuals = [a.parent if isinstance(a,SpanWindow) else a for a in actuals]
            window, = windows
            actuals.extend(places.values())
            actuals.extend((window.first,window.count))
        else:
            actuals.extend(places.values())
        self.emit(f'call {target} {" ".join(actuals)} -> {good} {bad}',node.token)
        payloads = {}
        for edge,label in (('ok',good),('err',bad)):
            self.mark(label)
            live = edges[edge]
            destination = done if edge == 'ok' else failure
            if binding.exits:
                _, tag, order = binding.exits[edge]
                destination = labels[tag] if labels is not None else done
                layout = dict(fn.result.variants())[tag]
                fields = []
                for name, kind in zip(order,layout):
                    width = self.checked.records[kind].width if kind in self.checked.records else 1
                    fields.extend(places[name if i==0 else f'{name}_{i}'] for i in range(width))
                if labels is not None:
                    payloads[tag] = fields
                else:
                    names = [n for n,_ in fn.result.variants()]
                    self.emit(f'set {outputs[0]} {names.index(tag)}',node.token)
                    self.copy_result(outputs[1:],(*fields,*(['0']*(len(outputs)-1-len(fields)))),node.token)
            elif edge == 'ok':
                for d,s in zip(outputs,outs):
                    self.emit(f'{"set" if s.type=="word" else "move"} {d} {places[s.name]}',node.token)
            for s in outs:
                if s.type == 'word':
                    # Locals have one occupancy on the common continuation.
                    if s.name not in live:
                        self.emit(f'set {places[s.name]} 0',node.token)
            self.emit(f'jump {destination}',node.token)
        if labels is None:
            self.mark(done)
        if taken:
            self.trap = failure
        return payloads


def project_returns(f, fn, part, mapped):
    """Commit a returned constructor directly to its physical Core continuation."""
    formals = [w.partition(':')[0].removesuffix('?') for w in
               part[0].split(' in ',1)[1].split(' ok ',1)[0].split() if w != 'val']
    inputs, outputs, edges = f.layout
    args, returned = formals[:len(inputs)], formals[len(inputs):]
    slots = {o.name:f'package_out_{i}' for i,o in enumerate(outputs)}
    header = f.header([*args,*slots.values()])
    lines, positions = [header], [fn.token.line]
    locations = {row['core_line']:row['line'] for row in mapped}
    locals_line = '  locals ' + ' '.join(v+':word' for v in returned)
    if part[1].lstrip().startswith('locals '):
        locals_line += ' ' + part[1].strip().removeprefix('locals ')
        first = 2
    else:
        first = 1
    lines.append(locals_line)
    positions.append(fn.token.line)
    def add(text, line):
        lines.append(text)
        positions.append(line)
    tags = list(f.module.variants(f.result))
    for i in range(first,len(part)):
        line = part[i]
        at = locations.get(i+1,fn.token.line)
        if line.strip() == 'return ok':
            ok_tag = f.exits['ok'][1]
            add(f'  eq {returned[0]} {tags.index(ok_tag)} -> package_ok package_err',at)
            for edge in ('ok','err'):
                add(f'package_{edge}:',at)
                _,tag,payload = f.exits[edge]
                j = 1
                for name,kind in zip(payload, f.module.variants(f.result)[tag]):
                    for k,carrier in enumerate(f.module.carriers(kind)):
                        dest = slots[name if not k else f'{name}_{k}']
                        add(f'  {"set" if carrier=="word" else "move"} {dest} {returned[j]}',at)
                        j += 1
                for v in returned:
                    add('  drop '+v,at)
                add('  return '+edge,at)
        elif line.strip() == 'return err':
            # Package admission must prove this source-failure marker unreachable.
            add('  fault',at)
        else:
            add(line,at)
    return lines, [dict(core_line=i,line=n) for i,n in enumerate(positions,1)]


def forwarding_body(declaration, fn, calls):
    """Forward a typed tail call when its actuals are distinct incoming places."""
    if declaration is None or declaration.exits or len(fn.body) != 1 or fn.body[0].kind != 'return':
        return None
    call = fn.body[0].children[0]
    target = calls.get(call.value) if call.kind == 'call' else None
    if target is None or target.exits or any(child.kind != 'name' for child in call.children):
        return None
    if any(p.mode == 'take' for p in (*declaration.params, *target.params)):
        return None
    names = [child.value for child in call.children]
    if len(set(names)) != len(names):
        return None
    ins, outs, _ = declaration.layout
    formals = [f'p{i}' for i in range(len(ins))]
    result = [f'r{i}' for i in range(len(outs))]
    inputs = {}
    offset = 0
    for (name, _), param in zip(fn.params, declaration.params):
        width = len(declaration.module.carriers(param.type, param.mode))
        inputs[name.text] = formals[offset:offset + width]
        offset += width
    args = [slot for name in names for slot in inputs[name]]
    lines = [declaration.header([*formals, *result]), f'  call {target.symbol} {" ".join([*args, *result])} ?',
             '  return ok', 'end', '']
    return lines, [dict(core_line=2, line=call.token.line), dict(core_line=3, line=fn.body[0].token.line)]


def lower(contract, files, imports, core_names, *, library=None, parsed=None):
    result = {}
    for path, source in files.items():
        decls = Declarations(contract, path, source, imports, parsed[path] if parsed is not None else None)
        checked = Checked(source,library,parsed=decls,source_profile=DEFAULT_SOURCE_PROFILE)
        names = {n:f.symbol for n,f in decls.package_calls.items()}
        names.update({n:n for n in decls.defined if n not in names})
        adapters = ByteAdapters(set(names.values()) | core_names)
        task_emitter = partial(PackageEmitter, byte_adapters=adapters)
        tasks = TaskWorkers(checked, set(names.values()) | core_names, shared_names=names,
                            worker_emitter=task_emitter)
        lines = owned_values.definitions(checked)
        mapping = [1]*len(lines)
        for n,fn in checked.functions.items():
            if n not in decls.defined:
                continue
            f = decls.package_calls.get(n)
            direct = forwarding_body(f, fn, decls.package_calls)
            if direct is not None:
                part, mapped = direct
            else:
                emitter = PackageEmitter(checked,names,byte_adapters=adapters)
                emitter.task_workers = tasks
                part, mapped = emitter.procedure(fn, entry=f is not None, private=f is None,
                                                 stage_results=f is not None and f.exits is None,
                                                 checked_inputs=f is not None)
            if f is not None and direct is None:
                if f.exits:
                    part, mapped = project_returns(f, fn, part, mapped)
                else:
                    args = part[0].split(' in ',1)[1].split(' ok ',1)[0].split()
                    formals = [w.partition(':')[0].removesuffix('?') for w in args if w!='val']
                    part[0] = f.header(formals)
            source_lines = [fn.token.line]*len(part)
            for pos in mapped:
                source_lines[pos['core_line']-1] = pos['line']
            lines.extend(part)
            mapping.extend(source_lines)
        helper_map = []
        tasks.append(lines, helper_map)
        adapters.append(lines, helper_map)
        mapping.extend([1]*(len(lines)-len(mapping)))
        for pos in helper_map:
            mapping[pos['core_line']-1] = pos['line']
        result[path] = ('\n'.join(lines),mapping)
    return result
