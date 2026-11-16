"""Bounded word-call plans from checked Core declarations, not a second checker."""
from dataclasses import dataclass, replace
import os
from pathlib import Path

from .call_roles import Signature, consuming_input


def borrowed(formal):
    return any(formal.get(field) is not None
               for field in ('loanFrom', 'loanFromAny', 'pairedFrom'))


def scoped(nominal):
    return any(nominal.get(field) is not None
               for field in ('anchor', 'pairedRoots'))


class CallPlan:
    """Storage effects shared by scalar, outcome and owner bindings."""
    @property
    def owned_formals(self):
        return ()

    @property
    def consumed_inputs(self):
        return ()


@dataclass(frozen=True)
class WordCall(CallPlan):
    procedure: str
    inputs: tuple
    formals: tuple
    success: str | None
    error: str | None
    occupancy: tuple
    constants: tuple


@dataclass(frozen=True)
class OutcomeCall(CallPlan):
    procedure: str
    inputs: tuple
    formals: tuple
    success: tuple
    error: tuple
    occupancy: tuple
    readonly_inputs: tuple = ()
    # Exact Core kinds for new view plans. Older byte plans keep their existing
    # empty default and are interpreted as bytes by the byte adapter.
    readonly_types: tuple = ()


@dataclass(frozen=True)
class VariantCall(CallPlan):
    procedure: str
    inputs: tuple
    formals: tuple
    result: str
    storage: str
    copyable: bool
    alternatives: tuple
    owner: str | None = None
    signature: Signature | None = None

    @property
    def consumed_inputs(self):
        return (self.owner,) if self.owner is not None else ()


@dataclass(frozen=True)
class OwnerCall(WordCall):
    owner: str
    nominal: str
    mode: str

    @property
    def owned_formals(self):
        return (self.owner,)

    @property
    def consumed_inputs(self):
        return (self.owner,) if self.mode in ('take', 'transition') else ()


@dataclass(frozen=True)
class TransitionCall(OwnerCall):
    output_owner: str
    output_nominal: str
    retained_error: bool = False

    @property
    def owned_formals(self):
        return (self.owner, self.output_owner)


class CoreLibrary:
    @property
    def provider(self):
        return self

    @classmethod
    def for_source(cls, path, interface, output_directory=None):
        """Select the bounded Source word profile consistently across tools.

        The raw constructor keeps the older control for pinned experiments.
        Read-only bytes and word spans use separate checked binding plans.
        Instances and owner transitions retain their own gates; this grants no
        Source type admission or host authority.
        """
        return cls(path, interface, output_directory, experimental_word_outcomes=True,
                   source_byte_bindings=True, source_span_bindings=True,
                   source_host_bindings=True)

    def __init__(self, path, interface, output_directory=None, *, experimental_word_outcomes=False,
                 experimental_byte_views=False, source_byte_bindings=False, source_span_bindings=False,
                 source_host_bindings=False):
        self.path = Path(path).resolve(strict=True)
        # Core source import paths are single tokens ending in .vive.
        if self.path.suffix != '.vive' or any(c.isspace() or c in '#"' for c in str(self.path)):
            raise ValueError('Core library path must be a single unquoted .vive import token')
        self.interface = interface
        self.resources = {}
        self.experimental_word_outcomes = experimental_word_outcomes
        if experimental_byte_views and not experimental_word_outcomes:
            raise ValueError('internal byte views require structured word outcomes')
        if source_byte_bindings and not experimental_word_outcomes:
            raise ValueError('Source byte bindings require structured word outcomes')
        if source_span_bindings and not experimental_word_outcomes:
            raise ValueError('Source span bindings require structured word outcomes')
        if source_host_bindings and not experimental_word_outcomes:
            raise ValueError('Source host bindings require structured word outcomes')
        self.experimental_byte_views = experimental_byte_views
        self.source_byte_bindings = source_byte_bindings
        self.source_span_bindings = source_span_bindings
        self.source_host_bindings = source_host_bindings
        self.names = {p['name'] for p in interface['procedures']}
        self.import_path = os.path.relpath(self.path, output_directory or Path.cwd())
        if any(c.isspace() or c in '#"' for c in self.import_path):
            raise ValueError('output location cannot produce a single-token Core library import')

    def procedure(self, name):
        proc = next((p for p in self.interface['procedures'] if p['name'] == name), None)
        if proc is None:
            raise ValueError(f'{name}: no public Core procedure with this name')
        return proc

    def bind(self, name, parameters, singletons=(None, None)):
        return self._bind_words(self.procedure(name), parameters, singletons)

    def _bind_words(self, proc, parameters, singletons, *, excluded=(), require_retained_inputs=False):
        name = proc['name']
        if name == 'surface_export':
            raise ValueError('surface_export is reserved for the generated entry')
        if any(proc[k] for k in ('params', 'keyParams', 'orderParams')):
            raise ValueError(f'{name}: generic Core calls require a separate profile')
        formals = [f for f in proc['formals'] if f not in excluded]
        if any(f['ty'] != {'kind': 'word'} or borrowed(f) for f in formals):
            raise ValueError(f'{name}: only ordinary word formals are admitted')
        live = [f for f in formals if f['entry']]
        if set(parameters) != {f['name'] for f in live} or len(parameters) != len(live):
            raise ValueError(f'{name}: input names must match the live Core formals exactly')
        # Direct word calls receive distinct value snapshots. The existing
        # emitter restores any vacant temporary before payload guards. Owner
        # projections deliberately keep their separate, narrower admission.
        if require_retained_inputs and any(not f['ok'] or not f['err'] for f in live):
            raise ValueError(f'{name}: each input word must remain present on both exits')
        vacant = [f for f in formals if not f['entry']]
        good = [f for f in vacant if f['ok']]
        bad = [f for f in vacant if f['err']]
        if (len(good) > 1 or len(bad) > 1 or
            any(not group and singleton is None for group, singleton in zip((good, bad), singletons)) or
            any(not f['ok'] and not f['err'] for f in vacant)):
            raise ValueError(f'{name}: each exit needs one unambiguous output word or an explicit singleton payload')
        return WordCall(name, tuple(parameters), tuple(f['name'] for f in formals),
                        good[0]['name'] if good else None, bad[0]['name'] if bad else None,
                        tuple((f['entry'], f['ok'], f['err']) for f in formals),
                        tuple(None if group else constant for group, constant in zip((good, bad), singletons)))

    def variant_call(self, name, parameters, outcome, resources, owner_inputs=()):
        """Bind the cases Core actually exposes on a single nominal result."""
        proc = self.procedure(name)
        formals = proc['formals']
        outputs = [f for f in formals if not f['entry']]
        if len(outputs) != 1 or outputs[0]['ty']['kind'] != 'nominal':
            return None
        result = outputs[0]
        ty = result['ty']
        nominal = next((r for r in self.interface['nominals'] if r['name'] == ty['name']), None)
        if nominal is None or not nominal.get('alternatives'):
            return None
        if proc['params'] or borrowed(result) or not result['ok'] or result['err']:
            raise ValueError(f'{name}: a stored alternative requires a concrete success-only result')
        inputs = [f for f in formals if f['entry']]
        owner, signature = None, None
        if owner_inputs:
            parameters, owner, signature = consuming_input(
                proc, parameters, self.interface['nominals'], owner_inputs)
        elif (sorted(parameters) != sorted(f['name'] for f in inputs) or
                any(f['ty'] != {'kind': 'word'} or borrowed(f) or not f['ok'] or not f['err'] for f in inputs)):
            raise ValueError(f'{name}: the case-returning provider must retain its declared word inputs')
        args = ty['arguments']
        bindings = dict(zip(nominal['params'], args, strict=True))
        schema = dict(outcome.variants())
        arms = nominal['alternatives']
        if set(schema) != {arm['name'] for arm in arms}:
            raise ValueError(f'{name}: the Surface and Core alternatives differ')
        def spelling(t):
            if t['kind'] == 'nominal':
                args = t['arguments']
                return t['name'] + ('<' + ','.join(map(spelling, args)) + '>' if args else '')
            if 'element' in t:
                return t['kind'] + '<' + spelling(t['element']) + '>'
            return t['kind']

        for arm in arms:
            fields = [bindings[t['name']] if t['kind'] == 'parameter' else t for t in arm['payload']]
            expected = [resources.get(kind, 'word') for kind in schema[arm['name']]]
            if [spelling(t) for t in fields] != expected:
                raise ValueError(f"{name}: incompatible payload for case {arm['name']}")
        owners = any(kind in resources for fields in schema.values() for kind in fields)
        if owner is not None and not owners:
            raise ValueError(f'{name}: consumed case inputs require an owner-bearing variant result')
        copyable = not owners and {'copy','forget'} <= set(nominal.get('derives', ()))
        return VariantCall(name, tuple(parameters), tuple(f['name'] for f in formals), result['name'],
                           spelling(ty), copyable, tuple(schema.items()), owner, signature)

    def bind_outcome(self, name, parameters, success_count, error_count):
        """Internal ordinary-word profile; declarations remain Core's authority."""
        if not self.experimental_word_outcomes:
            raise ValueError('structured word outcomes require the internal provider option')
        if not all(type(n) is int and 0 <= n <= 3 for n in (success_count, error_count)):
            raise ValueError('structured word payloads require zero to three fields per exit')
        proc = next((p for p in self.interface['procedures'] if p['name'] == name), None)
        if proc is None or name == 'surface_export':
            raise ValueError(f'{name}: requires an unreserved public Core procedure')
        return self._bind_outcomes(proc, parameters, success_count, error_count)

    def _bind_outcomes(self, proc, parameters, success_count, error_count, readonly=()):
        name = proc['name']
        if name == 'surface_export':
            raise ValueError(f'{name}: requires an unreserved public Core procedure')
        if any(proc[k] for k in ('params', 'keyParams', 'orderParams')):
            raise ValueError(f'{name}: generic Core calls require a separate profile')
        formals = proc['formals']
        if any((f['ty'] != {'kind': 'word'} and f['name'] not in readonly) or borrowed(f) for f in formals):
            raise ValueError(f'{name}: structured experiment requires ordinary word formals')
        live = [f for f in formals if f['entry']]
        if set(parameters) != {f['name'] for f in live} or len(parameters) != len(live):
            raise ValueError(f'{name}: input names must match live Core formals exactly')
        vacant = [f for f in formals if not f['entry']]
        good = tuple(f['name'] for f in vacant if f['ok'])
        bad = tuple(f['name'] for f in vacant if f['err'])
        if (len(good) != success_count or len(bad) != error_count or
                any(not f['ok'] and not f['err'] for f in vacant)):
            raise ValueError(f'{name}: structured exit payload arity must match every vacant formal exactly')
        return OutcomeCall(name, tuple(parameters), tuple(f['name'] for f in formals), good, bad,
                           tuple((f['entry'], f['ok'], f['err']) for f in formals), readonly)

    def bind_byte_outcome(self, name, parameters, readonly_input, success_count, error_count):
        """Internal synchronous root; output planning cannot grant view authority."""
        if not (self.experimental_byte_views or self.source_byte_bindings):
            raise ValueError('byte views require the internal provider option')
        proc = self.procedure(name)
        views = [f for f in proc['formals'] if f['ty'] != {'kind':'word'}]
        if len(views) != 1:
            raise ValueError(f'{name}: requires one read-only byte input')
        view, = views
        if view['name'] != readonly_input:
            raise ValueError(f'{name}: Source view parameter {readonly_input!r} must match '
                             f'the checked Core byte formal {view["name"]!r}')
        if (view['ty'] != {'kind':'bytes'} or borrowed(view) or
                tuple(view[k] for k in ('entry','ok','err')) != (True,True,True)):
            raise ValueError(f'{name}: byte input must retain its unborrowed read-only root on both exits')
        if not all(type(n) is int and 0 <= n <= 3 for n in (success_count, error_count)):
            raise ValueError('structured word payloads require zero to three fields per exit')
        return self._bind_outcomes(proc, parameters, success_count, error_count, (view['name'],))

    def bind_mutable_byte_outcome(self, name, parameters, mutable_input, success_count, error_count):
        """An exact retained writable descriptor, never a readonly grant."""
        if not self.source_byte_bindings:
            raise ValueError('mutable bytes require normal Source provider bindings')
        proc = self.procedure(name)
        views = [formal for formal in proc['formals'] if formal['ty'] != {'kind': 'word'}]
        if len(views) != 1:
            raise ValueError(f'{name}: requires exactly one mutable byte input')
        view, = views
        if (view['name'] != mutable_input or view['ty'] != {'kind': 'mutbytes'} or borrowed(view) or
                any(view[edge] is not True for edge in ('entry', 'ok', 'err'))):
            raise ValueError(f'{name}: mutable byte input must retain its exact root on both exits')
        if not all(type(n) is int and 0 <= n <= 3 for n in (success_count, error_count)):
            raise ValueError('structured word payloads require zero to three fields per exit')
        plan = self._bind_outcomes(proc, parameters, success_count, error_count, (view['name'],))
        return replace(plan, readonly_types=((view['name'], 'mutbytes'),))


    def bind_word_span_outcome(self, name, parameters, readonly_input, success_count, error_count):
        """Bind one exact retained span; byte flags confer no span authority.

        These are checked declaration shapes, not element-domain or provider
        effect promises. Ordinary word inputs retain their snapshot semantics.
        """
        if not self.source_span_bindings:
            raise ValueError('word spans require the Source span binding option')
        proc = self.procedure(name)
        views = [f for f in proc['formals'] if f['ty'] != {'kind': 'word'}]
        if len(views) != 1:
            raise ValueError(f'{name}: requires one read-only span input')
        view, = views
        if (view['name'] != readonly_input or view['ty'] != {'kind': 'span'} or borrowed(view) or
                any(view[k] is not True for k in ('entry', 'ok', 'err'))):
            raise ValueError(f'{name}: span input must retain its unborrowed read-only root on both exits')
        if not all(type(n) is int and 0 <= n <= 3 for n in (success_count, error_count)):
            raise ValueError('structured word payloads require zero to three fields per exit')
        plan = self._bind_outcomes(proc, parameters, success_count, error_count, (view['name'],))
        return replace(plan, readonly_types=((view['name'], 'span'),))

    def bind_host_outcome(self, name, parameters, host_inputs, success_count, error_count):
        """Bind exact retained host roots; raw byte/span options grant nothing.

        This validates checked declaration shapes, not getter purity, native
        target support or the provenance of an arbitrary metadata dictionary.
        """
        if not self.source_host_bindings:
            raise ValueError('host records require the Source host binding option')
        from .host_schemas import build_host_schemas
        pairs = tuple(host_inputs)
        if not 1 <= len(pairs) <= 2 or len({n for n, _ in pairs}) != len(pairs):
            raise ValueError('host binding requires one or two distinct named roots')
        roots = dict(pairs)
        build_host_schemas(self.interface, roots.values())
        if not all(type(n) is int and 0 <= n <= 3 for n in (success_count, error_count)):
            raise ValueError('structured word payloads require zero to three fields per exit')
        matches = [p for p in self.interface['procedures'] if p['name'] == name]
        if len(matches) != 1:
            raise ValueError(f'{name}: requires one unambiguous public Core procedure')
        proc, = matches
        formals = proc['formals']
        if len({f['name'] for f in formals}) != len(formals):
            raise ValueError(f'{name}: duplicate Core formal names')
        if any(type(f.get(k)) is not bool for f in formals for k in ('entry', 'ok', 'err')):
            raise ValueError(f'{name}: Core formal occupancy must use Boolean facts')
        views = [f for f in formals if f['ty'] != {'kind': 'word'}]
        if len(views) != len(roots) or {f['name'] for f in views} != set(roots):
            raise ValueError(f'{name}: host input names and kinds must match exactly')
        for view in views:
            if (view['ty'] != {'kind': 'host-record', 'name': roots[view['name']]} or
                    borrowed(view) or view.get('valueInput') is not True or
                    any(view[k] is not True for k in ('entry', 'ok', 'err'))):
                raise ValueError(f'{name}: host inputs require exact retained val roots on both exits')
        plan = self._bind_outcomes(proc, parameters, success_count, error_count, tuple(roots))
        return replace(plan, readonly_types=pairs)

    def bind_owner(self, name, parameters, nominal, mode, owner_input, singletons):
        """One explicit opaque owner; ordinary exit masks are not effect facts."""
        declaration = next((n for n in self.interface['nominals'] if n['name'] == nominal), None)
        if (declaration is None or declaration['hostOwned'] or declaration['constructible'] or
                declaration['params'] or scoped(declaration)):
            raise ValueError(f'{nominal}: requires an opaque nongeneric ordinary Core nominal')
        ty = {'kind': 'nominal', 'name': nominal, 'arguments': []}
        return self._bind_owner_type(name, parameters, nominal, ty, mode, owner_input,
                                     singletons, require_retained_inputs=True)

    def _bind_owner_type(self, name, parameters, nominal, ty, mode, owner_input,
                         singletons, *, require_retained_inputs):
        """Common physical call shape; callers separately admit representations."""
        proc = self.procedure(name)
        owners = [f for f in proc['formals'] if f['ty'] != {'kind': 'word'}]
        if len(owners) != 1 or owners[0]['ty'] != ty or borrowed(owners[0]):
            raise ValueError(f'{name}: requires exactly one unborrowed {nominal} formal')
        owner = owners[0]
        expected = {'acquire': (False, True, False), 'edit': (True, True, True), 'take': (True, False, False)}[mode]
        if tuple(owner[k] for k in ('entry', 'ok', 'err')) != expected:
            raise ValueError(f'{name}: owner occupancy does not match {mode}')
        if mode != 'acquire' and parameters.count(owner_input) != 1:
            raise ValueError(f'{name}: declare the owner input exactly once')
        words = self._bind_words(proc, [p for p in parameters if p != owner_input], singletons,
                                 excluded=(owner,), require_retained_inputs=require_retained_inputs)
        # There is exactly one owner formal, already checked by nominal/mode.
        # Its Surface spelling need not repeat a Core keyword such as resource.
        mapped = tuple(owner['name'] if p == owner_input else p for p in parameters)
        return OwnerCall(name, mapped, tuple(f['name'] for f in proc['formals']),
                         words.success, words.error,
                         tuple((f['entry'], f['ok'], f['err']) for f in proc['formals']),
                         words.constants, owner['name'], nominal, mode)

    def bind_transition(self, name, parameters, nominal, mode, owner_input,
                        output_nominal, scalar_kinds, singletons, error_nominal=None):
        """Transfer one owner into the selected ordinary outcome."""
        error_nominal = output_nominal if error_nominal is None else error_nominal
        if mode != 'take':
            raise ValueError(f'{name}: owner transitions require a consuming input')
        for kind in (nominal, output_nominal):
            declaration = next((n for n in self.interface['nominals'] if n['name'] == kind), None)
            if (declaration is None or declaration['hostOwned'] or declaration['constructible'] or
                    declaration['params'] or scoped(declaration)):
                raise ValueError(f'{kind}: requires an opaque nongeneric ordinary Core nominal')
        proc = self.procedure(name)
        owners = [f for f in proc['formals'] if f['ty'] != {'kind': 'word'}]
        live = [f for f in owners if f['entry']]
        vacant = [f for f in owners if not f['entry']]
        ty = lambda kind: {'kind': 'nominal', 'name': kind, 'arguments': []}
        if (len(live) != 1 or len(vacant) != 1 or live[0]['ty'] != ty(nominal) or
                vacant[0]['ty'] != ty(output_nominal) or any(borrowed(f) for f in owners)):
            raise ValueError(f'{name}: requires one input owner and one exact returned owner slot')
        owner, returned = live[0], vacant[0]
        retained_error = owner['err'] and not returned['err']
        if (owner['ok'] or not returned['ok'] or owner['err'] == returned['err'] or
                error_nominal != (nominal if retained_error else output_nominal)):
            raise ValueError(f'{name}: each exit requires exactly its declared owner; refusal may retain the input')
        if parameters.count(owner_input) != 1:
            raise ValueError(f'{name}: declare the owner input exactly once')
        words = self._bind_words(proc, [p for p in parameters if p != owner_input], singletons,
                                 excluded=owners, require_retained_inputs=True)
        if any(kind is None and field is not None for kind, field in
               zip(scalar_kinds, (words.success, words.error))):
            raise ValueError(f'{name}: returned scalar words require explicit outcome payloads')
        return TransitionCall(name, tuple(owner['name'] if p == owner_input else p for p in parameters),
            tuple(f['name'] for f in proc['formals']), words.success, words.error,
            tuple((f['entry'], f['ok'], f['err']) for f in proc['formals']), words.constants,
            owner['name'], nominal, 'transition', returned['name'], output_nominal, retained_error)
