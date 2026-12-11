"""Isolated typed arithmetic frontend and Clang bridge; not the full proposed language."""
import ctypes
import functools
import re
import shutil
import subprocess
import time
from pathlib import Path


class Diagnostic(Exception):
    def __init__(self, code, message, offset=0):
        self.code, self.message, self.offset = code, message, offset
        super().__init__(message)

    def as_dict(self):
        return dict(code=self.code, message=self.message, byte_offset=self.offset)


TOKEN = re.compile(r'(\s+|//[^\n]*|/\*[\s\S]*?\*/)|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|->|\.\.|==|!=|<=|>=|&&|\|\||[{}()[\],;:.+*/%<>=!\-]')
PREC = {'||': 1, '&&': 2, '==': 3, '!=': 3, '<': 4, '<=': 4, '>': 4, '>=': 4,
        '+': 5, '-': 5, '*': 6, '/': 6, '%': 6}
KEYWORDS = {'fn', 'pub', 'module', 'domain', 'let', 'var', 'if', 'else', 'while', 'return', 'true', 'false', 'i64', 'bool'}
BUILTINS = {'wrapping_add': dict(params=[('left', 'i64'), ('right', 'i64')], result='i64')}


class Program(list):
    """Function sequence with optional source-domain and closed-interface metadata."""
    def __init__(self, domains, functions=()):
        super().__init__(functions)
        self.domains = domains
        self.manifest = None
        self.public_exports = None


class Parser:
    def __init__(self, source):
        self.tokens = []
        self.domains = {}
        pos = 0
        extra_bytes = 0
        for match in TOKEN.finditer(source):
            if match.start() != pos:
                break
            value = match[0]
            if match.lastindex:
                # Identifiers and operators are ASCII. Only trivia can make a
                # character position differ from the byte offset in a diagnostic.
                if not value.isascii():
                    extra_bytes += len(value.encode()) - len(value)
            else:
                self.tokens.append((value, pos + extra_bytes))
            pos = match.end()
        if pos != len(source):
            raise Diagnostic('E0001', 'Unexpected character', pos + extra_bytes)
        self.tokens.append(('<eof>', pos + extra_bytes))
        self.index = 0

    def peek(self):
        return self.tokens[self.index][0]

    def pop(self):
        token = self.tokens[self.index]
        self.index += 1
        return token[0]

    def fail(self, message):
        raise Diagnostic('E0001', message, self.tokens[min(self.index, len(self.tokens) - 1)][1])

    def expect(self, value):
        if self.peek() != value:
            self.fail(f'Expected {value}, found {self.peek()}')
        self.pop()

    def name(self):
        value = self.peek()
        if not re.fullmatch('[A-Za-z_][A-Za-z_0-9]*', value) or value in KEYWORDS:
            self.fail('Expected an identifier')
        return self.pop()

    def type(self):
        if self.peek() not in ('i64', 'bool') and self.peek() not in self.domains:
            self.fail('Expected a declared numeric domain, i64 or bool')
        return self.pop()

    def bound(self):
        sign = -1 if self.peek() == '-' else 1
        if sign == -1:self.pop()
        token = self.pop()
        if not token.isdigit() or len(token)>19:
            self.fail('Expected a signed integer domain bound')
        return sign*int(token)

    def program(self):
        functions = Program(self.domains)
        if self.peek() == 'module':
            self.pop(); self.name()
            while self.peek() == '.':
                self.pop(); self.name()
            self.expect(';')
        while self.peek() != '<eof>':
            if self.peek() == 'domain':
                if functions:self.fail('Declare numeric domains before functions')
                self.pop();name=self.name();self.expect('=');low=self.bound();self.expect('..');high=self.bound();self.expect(';')
                if name in self.domains:raise Diagnostic('E0300',f'Duplicate domain {name}')
                if not -9223372036854775808<=low<=high<=9223372036854775807:
                    raise Diagnostic('E0300','Domain requires nonempty bounds within the current signed 64-bit transport')
                self.domains[name]=(low,high)
                continue
            public = self.peek() == 'pub'
            if self.peek() == 'pub':
                self.pop()
            self.expect('fn')
            name = self.name(); self.expect('(')
            params = []
            if self.peek() != ')':
                while True:
                    pname = self.name();ptype=None
                    if self.peek()==':':self.pop();ptype=self.type()
                    elif not self.domains:self.fail('Expected an explicit parameter type')
                    params.append((pname, ptype))
                    if self.peek() != ',':
                        break
                    self.pop()
            self.expect(')');result=None
            if self.peek()=='->':self.pop();result=self.type()
            elif not self.domains:self.fail('Expected an explicit result type')
            functions.append(dict(name=name, params=params, result=result, body=self.block(),public=public))
        if not functions:
            self.fail('Expected at least one function')
        return functions

    def block(self):
        self.expect('{'); statements = []
        while self.peek() not in ('}', '<eof>'):
            statements.append(self.statement())
        self.expect('}')
        return statements

    def statement(self):
        token = self.peek()
        if token in ('let', 'var'):
            mutable = self.pop() == 'var'; name = self.name(); annotation = None
            if self.peek() == ':':
                self.pop(); annotation = self.type()
            self.expect('='); value = self.expr(); self.expect(';')
            return ('bind', name, mutable, annotation, value)
        if token == 'return':
            self.pop(); value = self.expr(); self.expect(';')
            return ('return', value)
        if token in ('if', 'while'):
            self.pop(); condition = self.expr(); body = self.block()
            if token == 'while':
                return ('while', condition, body)
            other = []
            if self.peek() == 'else':
                self.pop()
                other = [self.statement()] if self.peek() == 'if' else self.block()
            return ('if', condition, body, other)
        if re.fullmatch('[A-Za-z_][A-Za-z_0-9]*', token) and self.tokens[self.index + 1][0] == '=':
            name = self.name(); self.expect('='); value = self.expr(); self.expect(';')
            return ('assign', name, value)
        value = self.expr(); self.expect(';')
        return ('expr', value)

    def expr(self, minimum=0):
        token = self.pop()
        if token=='-' and self.domains and self.peek().isdigit():
            raw=self.pop()
            if len(raw)>19 or int(raw)>9223372036854775808:raise Diagnostic('E0107','Integer literal exceeds prototype transport')
            left=('int',-int(raw))
        elif token in ('-', '!'):
            left = ('unary', token, self.expr(7))
        elif token == '(':
            left = self.expr(); self.expect(')')
        elif token.isdigit():
            value = int(token)
            if value > 9223372036854775807:
                raise Diagnostic('E0107', 'Integer literal exceeds i64')
            left = ('int', value)
        elif token in ('true', 'false'):
            left = ('bool', token == 'true')
        elif re.fullmatch('[A-Za-z_][A-Za-z_0-9]*', token) and token not in KEYWORDS:
            left = ('name', token)
            if self.peek() == '(':
                self.pop(); args = []
                if self.peek() != ')':
                    while True:
                        args.append(self.expr())
                        if self.peek() != ',':
                            break
                        self.pop()
                self.expect(')'); left = ('call', token, args)
        else:
            self.fail(f'Expected expression, found {token}')
        while self.peek() in PREC and PREC[self.peek()] >= minimum:
            operator = self.pop(); right = self.expr(PREC[operator] + 1)
            if operator in ('<', '<=', '>', '>=', '==', '!=') and left[0] == 'binary' and left[1] in ('<', '<=', '>', '>=', '==', '!='):
                self.fail('Chained comparisons are not supported')
            left = ('binary', operator, left, right)
        return left


def check(functions):
    signatures = dict(BUILTINS)
    for function in functions:
        name = function['name']
        if name in signatures:
            raise Diagnostic('E0104', f'Duplicate function {name}')
        signatures[name] = function

    def expression(node, env):
        kind = node[0]
        if kind in ('int', 'bool'):
            return 'i64' if kind == 'int' else 'bool'
        if kind == 'name':
            if node[1] not in env:
                raise Diagnostic('E0101', f'Unknown binding {node[1]}')
            return env[node[1]][0]
        if kind == 'call':
            if node[1] not in signatures:
                raise Diagnostic('E0101', f'Unknown function {node[1]}')
            target = signatures[node[1]]
            if len(node[2]) != len(target['params']):
                raise Diagnostic('E0106', f'Wrong argument count for {node[1]}')
            for argument, (_, expected) in zip(node[2], target['params']):
                require(expression(argument, env), expected)
            return target['result']
        if kind == 'unary':
            expected = 'bool' if node[1] == '!' else 'i64'
            require(expression(node[2], env), expected)
            return expected
        operator = node[1]
        first, second = expression(node[2], env), expression(node[3], env)
        require(first, second)
        if operator in ('&&', '||'):
            require(first, 'bool'); return 'bool'
        if operator in ('==', '!='):
            return 'bool'
        require(first, 'i64')
        return 'bool' if operator in ('<', '<=', '>', '>=') else 'i64'

    def block(statements, env, expected_return):
        returns = False
        for statement in statements:
            kind = statement[0]
            if returns:
                raise Diagnostic('E0108', 'Unreachable statement after definite return')
            if kind == 'bind':
                _, name, mutable, annotation, value = statement
                if name in env:
                    raise Diagnostic('E0104', f'Duplicate or shadowed binding {name}')
                actual = expression(value, env)
                if annotation:
                    require(actual, annotation)
                env[name] = (actual, mutable)
            elif kind == 'assign':
                if statement[1] not in env:
                    raise Diagnostic('E0101', f'Unknown binding {statement[1]}')
                expected, mutable = env[statement[1]]
                if not mutable:
                    raise Diagnostic('E0103', f'Cannot assign immutable binding {statement[1]}')
                require(expression(statement[2], env), expected)
            elif kind == 'return':
                require(expression(statement[1], env), expected_return); returns = True
            elif kind == 'if':
                require(expression(statement[1], env), 'bool')
                first = block(statement[2], env.copy(), expected_return)
                second = block(statement[3], env.copy(), expected_return)
                returns = first and second
            elif kind == 'while':
                require(expression(statement[1], env), 'bool')
                block(statement[2], env.copy(), expected_return)
            else:
                expression(statement[1], env)
        return returns

    for function in functions:
        env = {}
        for name, ptype in function['params']:
            if name in env:
                raise Diagnostic('E0104', f'Duplicate parameter {name}')
            env[name] = (ptype, False)
        if not block(function['body'], env, function['result']):
            raise Diagnostic('E0105', f'Not every path returns from {function["name"]}')
    return functions


def require(actual, expected):
    if actual != expected:
        raise Diagnostic('E0102', f'Expected {expected}, found {actual}')


PRELUDE = '''typedef signed long long bl_i64;
typedef _Bool bl_bool;
_Static_assert(sizeof(bl_i64) == 8 && sizeof(unsigned long long) == 8, "Prototype requires 64-bit long long");
#define BL_MAX 9223372036854775807LL
#define BL_MIN (-BL_MAX - 1LL)
static bl_i64 bl_wrapping_add(bl_i64 a, bl_i64 b) {
    unsigned long long bits = (unsigned long long)a + (unsigned long long)b;
    bl_i64 result;
    __builtin_memcpy(&result, &bits, sizeof result);
    return result;
}
static bl_i64 bl_add(bl_i64 a, bl_i64 b) { bl_i64 r; if (__builtin_add_overflow(a,b,&r)) __builtin_trap(); return r; }
static bl_i64 bl_sub(bl_i64 a, bl_i64 b) { bl_i64 r; if (__builtin_sub_overflow(a,b,&r)) __builtin_trap(); return r; }
static bl_i64 bl_mul(bl_i64 a, bl_i64 b) {
#if defined(__wasm__)
    if (a > 0 ? (b > 0 ? a > BL_MAX / b : b < BL_MIN / a)
              : (b > 0 ? a < BL_MIN / b : a != 0 && b < BL_MAX / a)) __builtin_trap();
    return a*b;
#else
    bl_i64 result;
    if (__builtin_mul_overflow(a,b,&result)) __builtin_trap();
    return result;
#endif
}
static bl_i64 bl_div(bl_i64 a, bl_i64 b) { if (!b || (a==BL_MIN && b==-1)) __builtin_trap(); return a/b; }
static bl_i64 bl_rem(bl_i64 a, bl_i64 b) { if (!b || (a==BL_MIN && b==-1)) __builtin_trap(); return a%b; }
'''


def emit(functions, exports=None):
    exported = set(exports or ())
    helpers = {'+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'rem'}
    counter = 0

    def ordered(values, finish):
        nonlocal counter
        names, declarations = [], []
        for value in values:
            name = f'bl_tmp_{counter}'
            counter += 1
            names.append(name); declarations.append(f'__auto_type {name} = {value};')
        return '({ ' + ' '.join(declarations) + ' ' + finish(names) + '; })'

    def expr(node):
        kind = node[0]
        if kind == 'int': return '(-9223372036854775807LL-1LL)' if node[1]==-9223372036854775808 else str(node[1]) + 'LL'
        if kind == 'bool': return '((bl_bool)1)' if node[1] else '((bl_bool)0)'
        if kind == 'name': return 'v_' + node[1]
        if kind == 'call':
            prefix = 'bl_' if node[1] in BUILTINS else 'bl_fn_'
            return ordered([expr(a) for a in node[2]], lambda args: prefix + node[1] + '(' + ','.join(args) + ')')
        if kind == 'unary':
            return '((bl_bool)!' + expr(node[2]) + ')' if node[1] == '!' else 'bl_sub(0,' + expr(node[2]) + ')'
        operator, left, right = node[1], expr(node[2]), expr(node[3])
        if operator in helpers:
            return ordered([left, right], lambda args: f'bl_{helpers[operator]}({args[0]},{args[1]})')
        if operator in ('&&', '||'):
            return f'((bl_bool)({left} {operator} {right}))'
        return ordered([left, right], lambda args: f'((bl_bool)({args[0]} {operator} {args[1]}))')

    def body(statements, indent=1):
        lines = []
        for statement in statements:
            k = statement[0]; pad = '    ' * indent
            if k == 'bind':
                # C infers the initializer type without weakening frontend type checks.
                lines.append(pad + f'__auto_type v_{statement[1]} = {expr(statement[4])};')
            elif k == 'assign': lines.append(pad + f'v_{statement[1]} = {expr(statement[2])};')
            elif k == 'return': lines.append(pad + f'return {expr(statement[1])};')
            elif k in ('if', 'while'):
                lines.append(pad + f'{k} ({expr(statement[1])}) {{')
                lines.extend(body(statement[2], indent + 1)); lines.append(pad + '}')
                if k == 'if' and statement[3]:
                    lines.append(pad + 'else {'); lines.extend(body(statement[3], indent + 1)); lines.append(pad + '}')
            else: lines.append(pad + expr(statement[1]) + ';')
        return lines

    def signature(function):
        result = 'bl_i64' if function['result'] == 'i64' else 'bl_bool'
        args = ', '.join(('bl_i64' if t == 'i64' else 'bl_bool') + ' v_' + n for n, t in function['params']) or 'void'
        visibility = '__attribute__((visibility("default"))) ' if function['name'] in exported else ''
        storage = 'static ' if function.get('internal') else ''
        return f'{storage}{visibility}{result} bl_fn_{function["name"]}({args})'

    declarations, definitions = [PRELUDE], []
    for function in functions:
        head = signature(function)
        declarations.append(head + ';')
        definitions.append(head + ' {')
        definitions.extend(body(function['body']))
        definitions.append('}')
    return '\n'.join(declarations + definitions) + '\n'


def compile_source(source):
    functions = Parser(source).program()
    if functions.domains:
        from domain_frontend import infer_and_lower
        functions = infer_and_lower(functions)
    return check(functions)


@functools.lru_cache(maxsize=1)
def elf_linker():
    found=shutil.which('ld.lld')
    if found:return found
    if shutil.which('rustc'):
        sysroot=Path(subprocess.check_output(['rustc','--print','sysroot'],text=True).strip())
        found=list(sysroot.glob('lib/rustlib/*/bin/gcc-ld/ld.lld'))
        if found:return str(found[0])
    return None


def native_link_flags():
    flags=['-Wl,--gc-sections','-Wl,--build-id=none','-Wl,-z,relro,-z,now']
    linker=elf_linker()
    if linker:flags.append('-fuse-ld='+linker)
    return flags


def default_output(source, target):
    suffix = '.wasm' if target == 'wasm' else '.so'
    return Path('experiments/out') / (source.stem + suffix)


def build(source_path, target='native', profile='size', output=None, exports=None, unwind_tables='keep'):
    source = Path(source_path)
    return build_program(compile_source(source.read_text()), target, profile,
                         output or default_output(source, target), exports, unwind_tables)


def build_program(functions, target, profile, output, exports=None, unwind_tables='keep'):
    """Compile the same checked program whose entry and contracts the caller inspected."""
    if exports is None:
        exports = functions.public_exports
    if exports is not None:
        exports=sorted(set(exports))
        missing=set(exports)-{f['name'] for f in functions if not f.get('internal')}
        if missing:raise Diagnostic('T004','Unknown export: '+', '.join(sorted(missing)))
    clang = shutil.which('clang')
    if not clang:
        raise Diagnostic('T001', 'Clang is required for the feasibility bridge')
    output = Path(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    c_path = output.with_suffix('.c'); c_path.write_text(emit(functions,exports))
    flags = {'dev': ['-O0', '-g'], 'size': ['-Oz', '-Wl,--strip-all'], 'speed': ['-O3', '-Wl,--strip-all']}[profile]
    command = [clang, '-std=gnu11', '-fno-strict-aliasing', '-fno-fast-math', '-ffunction-sections', '-fdata-sections'] + flags
    if exports is not None:command+=['-fvisibility=hidden']
    if target == 'wasm':
        command += ['--target=wasm32', '-nostdlib', '-Wl,--no-entry']
        linker = shutil.which('wasm-ld')
        if not linker and shutil.which('rustc'):
            sysroot = subprocess.check_output(['rustc', '--print', 'sysroot'], text=True).strip()
            candidates = list(Path(sysroot).glob('lib/rustlib/*/bin/rust-lld'))
            if candidates:
                linker = output.parent.resolve() / 'toolchain/wasm-ld'
                linker.parent.mkdir(exist_ok=True)
                if not linker.exists():
                    linker.symlink_to(candidates[0])
        if linker:
            # Keep the symlink name. LLD selects its driver from the executable name.
            command.append(f'-fuse-ld={Path(linker).absolute()}')
        command += ['-Wl,--export=bl_fn_' + name for name in (exports if exports is not None else [f['name'] for f in functions])]
    else:
        command += ['-shared', '-fPIC', '-nostdlib'] + native_link_flags()
        command += ['-funwind-tables','-fasynchronous-unwind-tables'] if unwind_tables=='keep' else ['-fno-unwind-tables','-fno-asynchronous-unwind-tables']
    command += [str(c_path), '-o', str(output)]
    attempts=[]
    if target=='native' and profile=='size':
        # Release-only bounded search; parse and check once. Do not assume Oz
        # produces the smallest linked artifact. At equal bytes prefer O3/Os.
        candidates=[]
        for optimization in ('-O3','-Os','-Oz'):
            candidate=output.with_name(output.stem+'.opt'+optimization[2:]+output.suffix)
            invocation=[optimization if arg=='-Oz' else arg for arg in command]
            invocation[-1]=str(candidate)
            started=time.perf_counter();result=subprocess.run(invocation,capture_output=True,text=True)
            if result.returncode:raise Diagnostic('T002',result.stderr.strip())
            attempts.append(dict(optimization=optimization,bytes=candidate.stat().st_size,
                                 seconds=time.perf_counter()-started,command=invocation))
            candidates.append(candidate)
        selected=min(range(len(candidates)),key=lambda i:(attempts[i]['bytes'],i))
        staged=output.with_name(output.name+'.staged')
        shutil.copy2(candidates[selected],staged);staged.replace(output)
        command=attempts[selected]['command']
    else:
        started=time.perf_counter();result=subprocess.run(command,capture_output=True,text=True)
        if result.returncode:raise Diagnostic('T002',result.stderr.strip())
        attempts.append(dict(optimization=next(arg for arg in command if arg.startswith('-O')),
                             bytes=output.stat().st_size,seconds=time.perf_counter()-started,command=command))
    return dict(artifact=str(output), bytes=output.stat().st_size, target=target, profile=profile, command=command,
                implementation='numeric-domain-subset-v1' if functions.domains else 'arithmetic-feasibility-subset-v2', generated_c=str(c_path),
                exports=exports if exports is not None else [f['name'] for f in functions],
                backend_attempts=attempts,selection='smallest linked bytes; equal-size preference O3, Os, Oz' if target=='native' and profile=='size' else 'fixed optimization level',
                unwind_tables=unwind_tables if target=='native' else 'not-applicable',
                linker_policy='lld' if target=='native' and elf_linker() else ('system' if target=='native' else 'wasm'))


def run(source_path, value=10, entry='kernel', profile='size'):
    source = Path(source_path)
    functions = compile_source(source.read_text())
    function = next((f for f in functions if f['name'] == entry), None)
    if not function or [t for _, t in function['params']] != ['i64'] or function['result'] != 'i64':
        raise Diagnostic('T003', 'Run requires an entry with one i64 parameter and i64 result')
    if functions.domains and not function.get('public'):
        raise Diagnostic('T003', 'Run requires a public entry in the numeric-domain subset')
    if value < -9223372036854775808 or value > 9223372036854775807:
        raise Diagnostic('E0107', 'Run input exceeds i64')
    if functions.domains:
        contract = function['parameter_contracts'][0]
        if contract in functions.domains:
            low, high = functions.domains[contract]
            if not low <= value <= high:
                raise Diagnostic('E0304', f'Input {value} is outside {contract} [{low}, {high}]')
    result = build_program(functions, 'native', profile, default_output(source, 'native'))
    library = ctypes.CDLL(str(Path(result['artifact']).resolve()))
    callable_fn = getattr(library, 'bl_fn_' + entry)
    callable_fn.argtypes = [ctypes.c_longlong]; callable_fn.restype = ctypes.c_longlong
    return dict(result=callable_fn(value), artifact=result['artifact'], subset=result['implementation'])
