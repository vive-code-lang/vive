"""Resolve logical package members and submit source-mapped Core to normal admission."""
from pathlib import Path
from functools import lru_cache
import re

from cache import file_stamps
from surface.compiler.model import Diagnostic
from surface.compiler.package_contracts import ModuleContract, member_name


CALLS = {'call', 'tail', 'ranges.call', 'split.call', 'edit.call', 'parallel'}
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|#[^\n]*|[^\s#"]+')


@lru_cache
def frontend_stamps():
    compiler = Path(__file__).resolve().parents[3] / 'surface' / 'compiler'
    return file_stamps([Path(__file__), *sorted(compiler.glob('*.py'))])


def exported_member(pkg, image, name):
    if '.' not in name:
        return name
    module, local = name.rsplit('.', 1)
    api = image.get('logical', {}).get(pkg.identity+'/'+module, {})
    symbol = member_name(pkg.identity, module, local)
    if any(f['name'] == local for f in api.get('functions', ())):
        return symbol
    if local in api.get('core', {}):
        return api['core'][local]
    raise ValueError(f'{pkg.path}: unknown or private export {name}')


def call_names(line, resolve):
    """Resolve only grammar positions that name procedures, leaving labels and slots alone."""
    matches = list(TOKEN.finditer(line))
    words = [m[0] for m in matches]
    if not words or words[0].startswith(('#', '|')):
        return line
    start = int(words[0].endswith(':'))
    body = words[start:]
    if not body:
        return line
    if body[0] in CALLS:
        positions = [1]
        if body[0] == 'parallel':
            positions.extend(i+1 for i,w in enumerate(body) if w == '|')
    elif body[0] == 'fork':
        positions = [1, 2]
    elif body[:2] == ['match','call']:
        positions = [2]
    elif body[0] == 'bind':
        positions = [1, 2]
    else:
        return line
    for n in reversed(positions):
        if n >= len(body):
            continue
        m = matches[start+n]
        name, opening, params = m[0].partition('<')
        replacement = resolve(name)
        if replacement != name:
            line = line[:m.start()] + replacement + opening + params + line[m.end():]
    return line


class PackageSources:
    def __init__(self, pkg, available):
        self.pkg = pkg
        self.root = pkg.path.parent
        self.files = {}
        self.modules = {}
        self.raw = {}
        self.parsed = {}
        self.provider_modules = set()
        self.used = set()
        self.claims = {}
        self.external = {}
        for key, api in available.items():
            if key.startswith('module/'):
                module = ModuleContract.from_api(api)
                self.external.setdefault(module.name, []).append((key, module))

    def read(self, filename):
        path = self.root / filename
        canonical = path.resolve(strict=True)
        if not canonical.is_relative_to(self.root):
            raise ValueError(f'{path}: source lies outside package {self.pkg.identity}')
        for p in (path, canonical):
            self.files[str(p)] = None
        return canonical.read_text()

    def collect(self):
        for spec in self.pkg.modules:
            name = spec['name']
            if name in self.modules:
                raise ValueError(f'{self.pkg.path}: duplicate module {name}')
            if ref := spec.get('interface'):
                m = ModuleContract.read(name, self.read(ref), ref, self.pkg.identity)
            else:
                m = ModuleContract(name, self.pkg.identity, '', str(self.pkg.path))
            self.modules[name] = m
            for dialect in ('core', 'surface'):
                for path in spec.get(dialect, []):
                    if path in self.raw or path in self.pkg.sources:
                        raise ValueError(f'{self.pkg.path}: duplicate source {path}')
                    src = self.read(path)
                    self.raw[path] = (m, dialect, src)
                    if dialect == 'surface':
                        parsed = m.collect(src, path, definitions=True)
                        self.parsed[path] = parsed
                        if parsed.provider_targets:
                            self.provider_modules.add(name)
                    if dialect == 'core':
                        for line in src.splitlines():
                            words = line.split('#', 1)[0].split()
                            if words[:1] == ['proc'] and len(words) >= 2:
                                local = words[1].partition('<')[0]
                                m.core_symbols[local] = member_name(self.pkg.identity,name,local)
        self.scope = dict(self.modules)
        for name, items in self.external.items():
            for _,ext in items:
                self.scope[ext.package.split('@',1)[0]+'.'+ext.name] = ext
            if len(items) == 1 and name not in self.scope:
                self.scope[name] = items[0][1]
        for m in self.scope.values():
            m.scope = self.scope
        for m in self.modules.values():
            for target in m.imports.values():
                self.lookup_module(target)
            for f in m.functions.values():
                _ = f.layout
        return self

    def lookup_module(self, name):
        if name in self.modules:
            return self.modules[name]
        choices = self.external.get(name, [])
        if not choices and name in self.scope:
            candidate = self.scope[name]
            choices = [entry for entry in self.external.get(candidate.name,[]) if entry[1] is candidate]
        if len(choices) != 1:
            problem = 'ambiguous' if choices else 'unknown'
            raise ValueError(f'{self.pkg.path}: {problem} imported module {name}')
        key, module = choices[0]
        self.used.add(key)
        return module

    def resolve(self, m, aliases, name):
        if '.' in name:
            alias, local = name.rsplit('.',1)
            if alias != m.name and alias not in aliases:
                raise ValueError(f'{m.name}: module {alias} is not imported')
            target = m if alias == m.name else self.lookup_module(aliases[alias])
        else:
            target, local = m, name
        if f := target.functions.get(local):
            if target is not m and not f.public:
                raise ValueError(f'{target.name}.{local} is private')
            return f.symbol
        if (symbol := target.core_symbols.get(local)) is not None:
            return symbol
        if name.startswith('mixed_') or target is not m:
            raise ValueError(f'unknown or private member {target.name}.{local}')
        return name

    def claim(self, m, name, path, line):
        key = (m.name, name)
        if key in self.claims:
            raise ValueError(f'{path}:{line}: duplicate implementation of {m.name}.{name}; first at {self.claims[key]}')
        self.claims[key] = f'{path}:{line}'

    def core(self, m, src, path):
        aliases = dict(m.imports)
        lines, mapping, members = [], [], []
        private_names = {match[1] for match in re.finditer(r'(?m)^\s*private\s+proc\s+([\w-]+)',src)}
        for number, line in enumerate(src.splitlines(), 1):
            words = line.split('#',1)[0].split()
            if words[:1] == ['import'] and len(words) in (2, 4) and (
                    words[1] in self.scope or words[1] in self.external):
                self.lookup_module(words[1])
                aliases[words[-1] if len(words) == 4 else words[1].split('.')[-1]] = words[1]
                line = ''
            elif words[:1] == ['implements']:
                if len(words)<3 or words[2] != 'in' or words[1] not in m.functions:
                    raise ValueError(f'{path}:{number}: expected implements MEMBER in FORMALS from {m.name}')
                f = m.functions[words[1]]
                self.claim(m, f.name, path, number)
                names = words[3:]
                ins, outs, _ = f.layout
                if [n.endswith('?') for n in names] != [False]*len(ins)+[True]*len(outs):
                    f.problem(f'{path}:{number}: output formals must be marked vacant (?)')
                line = f.header([n.removesuffix('?') for n in names])
                members.append(f.symbol)
            elif words[:1] == ['proc'] and len(words)>1:
                name, sep, ts = words[1].partition('<')
                if name in m.functions:
                    raise ValueError(f'{path}:{number}: use implements {name} for its declared shared signature')
                self.claim(m,name,path,number)
                symbol = m.core_symbols[name]
                line = line.replace(words[1], symbol+sep+ts, 1)
                members.append(symbol)
            else:
                def target(name):
                    return name if name in private_names else self.resolve(m, aliases, name)
                line = call_names(line, target)
            lines.append(line)
            mapping.append(number)
        return dict(disk=path,origin=m.name,text='\n'.join(lines),lines=mapping,functions=members,
                    definitions=members, privateMembers=[f.symbol for f in m.functions.values()
                                                       if not f.public and f.symbol in members])

    def lower(self, provider):
        from surface.compiler.core_calls import CoreLibrary
        overlays = []
        core_names = set()
        for path, (m, dialect, src) in self.raw.items():
            if dialect == 'core':
                overlay = self.core(m,src,path)
                core_names.update(overlay['functions'])
                overlays.append(overlay)
        for m in self.modules.values():
            files = {path:src for path,(owner,language,src) in self.raw.items() if owner is m and language=='surface'}
            if not files:
                continue
            from surface.compiler import package_bodies
            library = (CoreLibrary.for_source(self.root / next(iter(files)), provider())
                       if m.name in self.provider_modules else None)
            lowered = package_bodies.lower(m, files, self.scope, core_names, library=library, parsed=self.parsed)
            for path in files:
                for target,_ in self.parsed[path].imports:
                    self.lookup_module(target.text)
            by_symbol = {f.symbol:f for f in m.functions.values()}
            for path,(text,locations) in lowered.items():
                members = []
                for match in re.finditer(r'(?m)^proc (\w+)\b', text):
                    if f := by_symbol.get(match[1]):
                        self.claim(m, f.name, path, f.line)
                        members.append(f.symbol)
                    else:
                        raise ValueError(f'{path}: unbound public Surface procedure {match[1]}')
                overlays.append(dict(disk=path,origin=m.name,text=text,lines=locations,functions=members,definitions=[],
                                     privateMembers=[f.symbol for f in m.functions.values()
                                                     if not f.public and f.symbol in members]))
        for m in self.modules.values():
            for f in m.functions.values():
                if (m.name,f.name) not in self.claims:
                    f.problem('missing implementation')
        self.check_cycles(overlays)
        return overlays

    def check_cycles(self, overlays):
        surface = {n for o in overlays if not o['definitions'] for n in o['functions']}
        if not surface:
            return
        graph = {}
        for o in overlays:
            current = None
            private_names = {m[1] for m in re.finditer(r'(?m)^private proc ([\w-]+)',o['text'])}
            for line in o['text'].splitlines():
                words = line.split()
                header = words[1:] if words[:1] == ['private'] else words
                if header[:1] == ['proc']:
                    n = header[1].partition('<')[0]
                    current = n if words[0] != 'private' else (o['disk'],n)
                    if not o['definitions']:
                        surface.add(current)
                    graph.setdefault(current,set())
                elif current is not None:
                    if words == ['end']:
                        current = None
                    else:
                        def target(n):
                            graph[current].add((o['disk'],n) if n in private_names else n)
                            return n
                        call_names(line,target)
        # Compute strong components once, without Python recursion on large packages.
        reverse = {n:[] for n in graph}
        order, visited = [], set()
        for n,children in graph.items():
            for child in children:
                if child in reverse:
                    reverse[child].append(n)
            pending = [(n,False)]
            while pending:
                current,leaving = pending.pop()
                if leaving:
                    order.append(current)
                elif current not in visited:
                    visited.add(current)
                    pending.append((current,True))
                    pending.extend((c,False) for c in graph.get(current,()) if c in graph)
        visited.clear()
        readable = {f.symbol:f'{m.name}.{n}' for m in self.modules.values() for n,f in m.functions.items()}
        for n in reversed(order):
            if n in visited:
                continue
            component, pending = set(), [n]
            while pending:
                current = pending.pop()
                if current not in visited:
                    visited.add(current)
                    component.add(current)
                    pending.extend(reverse[current])
            if component & surface and (len(component)>1 or n in graph[n]):
                names = ', '.join(sorted(str(readable.get(k,k)) for k in component))
                raise ValueError(f'{self.pkg.path}: recursive mixed call involving {names}')


def prepare(pkg, available, provider):
    try:
        sources = PackageSources(pkg, available).collect()
        overlays = sources.lower(provider)
        visible = [*sources.modules.values(), *(m for group in sources.external.values()
                   for key,m in group if key in sources.used)]
        contracts = [f.admission() for m in visible for f in m.functions.values()]
        return (overlays, list(sources.files), {m.package+'/'+m.name:m.api() for m in sources.modules.values()}, sources.used, contracts)
    except Diagnostic as e:
        raise ValueError(f'{e.token.source or pkg.path}:{e}') from e
