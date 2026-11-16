"""Logical package declarations and their ordinary Core calling conventions."""
from dataclasses import dataclass, field
from functools import cached_property

from .model import Function, HostType, ResultType, Token, fail
from .parser import Parser


def member_name(package, module, name):
    """Hex components keep independently built modules distinct in Core identifiers."""
    return 'mixed_' + '_'.join(part.encode().hex() for part in (package, module, name))


def type_data(kind):
    return kind.api() if isinstance(kind, (ResultType, HostType)) else kind


def type_from(data):
    if isinstance(data, str):
        return data
    if 'Result' in data:
        return ResultType(*data['Result'])
    return HostType(data['host'])


@dataclass(frozen=True)
class Parameter:
    name: str
    mode: str
    type: object


@dataclass(frozen=True)
class Slot:
    name: str
    type: str
    mode: str


@dataclass
class Callable:
    module: object
    name: str
    params: tuple
    result: object
    public: bool
    effects: tuple
    exits: dict | None
    line: int

    @property
    def symbol(self):
        if self.module.file_linkage:
            return self.name
        return member_name(self.module.package, self.module.name, self.name)

    def problem(self, message):
        raise ValueError(f'{self.module.filename}:{self.line}: {self.module.name}.{self.name}: {message}')

    def function(self, token, names=None, body=None):
        if names is None:
            names = [Token(p.name, token.line, token.column, token.source) for p in self.params]
        param_types = [(n, Token(str(p.type), n.line, n.column, n.source)) for n,p in zip(names,self.params)]
        fn = Function(token.text, token, self.public, param_types, self.result, body)
        fn.annotations = {n.text:p.type for n,p in zip(names,self.params)}
        fn.modes = {n.text:p.mode for n,p in zip(names,self.params) if p.mode != 'value'}
        fn.declared_effects = self.effects
        fn.source_exported = self.public
        return fn

    @cached_property
    def layout(self):
        inputs, outputs = [], {}
        for p in self.params:
            for i, kind in enumerate(self.module.carriers(p.type, p.mode)):
                name = p.name if i == 0 else f'{p.name}_{i}'
                inputs.append(Slot(name, kind, p.mode))
        if self.exits is None:
            kinds = self.module.carriers(self.result)
            outs = [Slot(f'result{i}', kind, 'out') for i, kind in enumerate(kinds)]
            return inputs, outs, {'ok': [s.name for s in outs], 'err': []}
        variants = self.module.variants(self.result)
        if set(variants) != {edge[1] for edge in self.exits.values()} or len(variants) != 2:
            self.problem('split exits must cover each of the two constructors exactly once')
        edges = {}
        for edge in ('ok', 'err'):
            live, tag, payload = self.exits[edge]
            fields = variants[tag]
            if len(payload) != len(fields):
                self.problem(f'{tag} needs {len(fields)} payloads, got {len(payload)}')
            by_name = {}
            for name, field_type in zip(payload, fields):
                if name in by_name and by_name[name] != field_type:
                    self.problem(f'exit output {name} has conflicting payload types')
                by_name[name] = field_type
            edges[edge] = []
            for name in live:
                field_type = by_name[name]
                for i, kind in enumerate(self.module.carriers(field_type)):
                    slot = name if i == 0 else f'{name}_{i}'
                    if slot in outputs and outputs[slot][1] != field_type:
                        self.problem(f'{name} has different types on the two exits')
                    outputs[slot] = (Slot(slot, kind, 'out'), field_type)
                    edges[edge].append(slot)
        return inputs, [s for s, _ in outputs.values()], edges

    def header(self, actuals=None):
        inputs, outputs, edges = self.layout
        slots = inputs + outputs
        names = list(actuals) if actuals is not None else [s.name for s in slots]
        if len(names) != len(slots) or len(set(names)) != len(names):
            self.problem(f'expected {len(slots)} distinct implementation formals')
        live = [n for n, s in zip(names, inputs) if s.mode != 'take']
        formals = [('val ' if s.mode == 'value' and s.type == 'word' else '') +
                   n + ('?' if s.mode == 'out' else '') + ':' + s.type for n, s in zip(names, slots)]
        out_names = dict(zip((s.name for s in outputs), names[len(inputs):]))
        def state(edge):
            return ' '.join(live + [out_names[n] for n in edges[edge]]) or '-'
        return f'proc {self.symbol} in {" ".join(formals)} ok {state("ok")} err {state("err")}'

    def api(self):
        return dict(name=self.name, params=[[p.name, p.mode, type_data(p.type)] for p in self.params],
                    result=type_data(self.result), public=self.public, effects=self.effects, exits=self.exits)

    def obligations(self):
        """Physical word refinements, including active variant payloads."""
        inputs, outputs, _ = self.layout
        result = []
        def walk(module, kind, slot, guards, when):
            if kind == 'Bool':
                form, data = 'domain', [0,1]
            elif isinstance(kind, ResultType):
                form, data = 'sum', kind.variants()
            elif isinstance(kind, str) and kind not in ('Bytes','Words'):
                module, name = module.resolve_type(kind)
                form,data = module.types[name]
            else:
                return 1
            def add(low, high):
                if (low,high) != (0,(1<<64)-1):
                    result.append(dict(when=when, slot=slot, low=low%(1<<64), high=high%(1<<64),
                                       wraps=low<0<=high, guards=guards))
            if form == 'domain':
                add(*data)
            elif form == 'record':
                start = slot
                for _,field in data:
                    slot += walk(module,type_from(field),slot,guards,when)
                return slot-start
            elif form == 'sum':
                add(0,len(data)-1)
                width = 1
                for tag,(_,fields) in enumerate(data):
                    offset = 1
                    for field in fields:
                        offset += walk(module,type_from(field),slot+offset,[*guards,[slot,tag]],when)
                    width = max(width,offset)
                return width
            return 1
        index = 0
        for p in self.params:
            index += walk(self.module,p.type,index,[],'entry')
        if self.exits:
            positions = {o.name:len(inputs)+i for i,o in enumerate(outputs)}
            variants = self.module.variants(self.result)
            for edge,(_,tag,payload) in self.exits.items():
                for n,k in zip(payload,variants[tag]):
                    walk(self.module,k,positions[n],[],edge)
        else:
            walk(self.module,self.result,len(inputs),[],'ok')
        return result

    def admission(self):
        return dict(name=self.symbol,site=f'{self.module.filename}:{self.line}: {self.module.name}.{self.name}',
                    ranges=self.obligations(),split=bool(self.exits),spawn='spawn' in self.effects)


@dataclass
class ModuleContract:
    name: str
    package: str
    source: str
    filename: str
    types: dict = field(default_factory=dict)
    functions: dict = field(default_factory=dict)
    public_types: set = field(default_factory=set)
    imports: dict = field(default_factory=dict)
    scope: dict = field(default_factory=dict, repr=False)
    core_symbols: dict = field(default_factory=dict)
    file_linkage: bool = False

    def collect(self, source, filename, *, definitions=False, parsed=None):
        parser = parsed
        if parser is None:
            parser = Parser(source, source_name=str(filename), allow_imports=True, package_interface=not definitions,
                            experimental_byte_views=definitions, implementations=self.functions if definitions else None)
            if definitions:
                parser.record_syntax = True
            name, domains, functions = parser.parse()
        else:
            name, domains, functions = parser.parsed_module
        if name != self.name:
            fail('S_MODULE', f'expected module {self.name}, found {name}', parser.tokens[1])
        types = {n: ['domain', list(bounds)] for n, bounds in domains.items()}
        types.update({n: ['record', [[f, type_data(t)] for f, t in r.fields]] for n, r in parser.records.items()})
        types.update({n: ['sum', [[tag, [type_data(t) for t in fields]] for tag, fields in s.variants()]]
                      for n, s in parser.sums.items()})
        types.update({n: ['resource', t.text if t else None] for n, t in parser.resources.items()})
        for n in types:
            if n in self.types:
                fail('S_DUPLICATE', f'duplicate shared type {n}', parser.declaration_tokens[n])
        self.types.update(types)
        self.public_types.update(parser.public & types.keys())
        if definitions:
            parser.provider_targets.update(n for n,f in functions.items()
                                           if f.body is None and n not in self.functions)
        for target,alias in parser.imports:
            if alias.text in self.imports and self.imports[alias.text] != target.text:
                fail('S_IMPORT', f'ambiguous shared type qualifier {alias.text}',alias)
            self.imports[alias.text] = target.text
        for n, fn in functions.items():
            if definitions and n in parser.implemented:
                continue
            if definitions and not fn.public:
                continue
            if not definitions and (fn.body is not None or fn.forwarding or fn.core_target or fn.lexical):
                fail('S_SIGNATURE', 'a package interface declares procedures without bodies', fn.token)
            if n in self.functions:
                fail('S_DUPLICATE', f'{n} already has a declaration in {self.filename}', fn.token)
            if any(p.text not in fn.annotations for p, _ in fn.params):
                fail('S_SIGNATURE', 'a shared parameter requires an explicit type', fn.token)
            params = tuple(Parameter(p.text, fn.modes.get(p.text, 'value'), fn.annotations[p.text]) for p, _ in fn.params)
            self.functions[n] = Callable(self,n,params,fn.result,fn.public,fn.declared_effects or (),fn.exit_projection,fn.token.line)
        return parser

    @classmethod
    def read(cls, module, source, filename, package=''):
        m = cls(module, package, source, str(filename))
        m.collect(source, filename)
        return m

    def resolve_type(self, name):
        if '.' in name:
            alias, local = name.rsplit('.', 1)
            other = self.scope.get(self.imports.get(alias, alias))
            if other is not None and local in other.public_types:
                return other, local
        if name not in self.types:
            raise ValueError(f'{self.filename}: unknown or private shared type {name}')
        return self, name

    def variants(self, kind):
        if isinstance(kind, ResultType):
            return dict(kind.variants())
        m, n = self.resolve_type(kind)
        tag, data = m.types[n]
        if tag != 'sum':
            raise ValueError(f'{self.filename}: {kind} has no constructors')
        return {v: [type_from(t) for t in fields] for v, fields in data}

    def carriers(self, kind, mode='value', visiting=()):
        if isinstance(kind, HostType):
            return [kind.name]
        if isinstance(kind, ResultType):
            sizes = [len(self.carriers(t, visiting=visiting)) for t in (kind.ok, kind.err)]
            return ['word'] * (1 + max(sizes))
        if kind == 'Bool':
            return ['word']
        if kind == 'Bytes' and mode in ('view', 'edit'):
            return ['mutbytes' if mode == 'edit' else 'bytes']
        if kind == 'Words' and mode == 'view':
            return ['span']
        m, n = self.resolve_type(kind)
        key = (m.package, m.name, n)
        if key in visiting:
            raise ValueError(f'{m.filename}: recursive shared value layout through {n}')
        form, data = m.types[n]
        if form == 'domain':
            return ['word']
        if form == 'resource':
            return [n]
        child = lambda t: m.carriers(type_from(t), visiting=(*visiting, key))
        if form == 'record':
            return [k for _, t in data for k in child(t)]
        width = max(sum(len(child(t)) for t in fields) for _, fields in data)
        return ['word'] * (1 + width)

    def api(self):
        # Private layout dependencies of a public type are part of its representation.
        used = set(self.public_types)
        def mark(t):
            if isinstance(t, ResultType):
                mark(t.ok)
                mark(t.err)
            elif isinstance(t, str) and t in self.types:
                used.add(t)
        for f in self.functions.values():
            if f.public:
                mark(f.result)
                for p in f.params:
                    mark(p.type)
        pending = list(used)
        done = set()
        while pending:
            n = pending.pop()
            if n in done:
                continue
            done.add(n)
            form, data = self.types[n]
            children = ([t for _, t in data] if form == 'record' else
                        [t for _, ts in data for t in ts] if form == 'sum' else [])
            for t in children:
                t = type_from(t)
                for child in ((t.ok, t.err) if isinstance(t, ResultType) else (t,)):
                    if isinstance(child, str) and child in self.types:
                        pending.append(child)
        return dict(module=self.name, package=self.package, types={n:self.types[n] for n in sorted(done)},
                    core=self.core_symbols,
                    public_types=sorted(self.public_types), imports=self.imports,
                    functions=[f.api() for f in self.functions.values() if f.public])

    @classmethod
    def from_api(cls, api):
        m = cls(api['module'], api['package'], '', api['package']+'/'+api['module'],
                types=api['types'], public_types=set(api['public_types']), imports=api['imports'])
        m.core_symbols = api.get('core', {})
        for f in api['functions']:
            params = tuple(Parameter(n, mode, type_from(t)) for n, mode, t in f['params'])
            m.functions[f['name']] = Callable(m, f['name'], params, type_from(f['result']), f['public'],
                                              tuple(f['effects']), f['exits'], 0)
        return m
