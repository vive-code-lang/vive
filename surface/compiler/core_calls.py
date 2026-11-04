"""Bounded word-call plans from checked Core declarations, not a second checker."""
from dataclasses import dataclass, replace
import os
from pathlib import Path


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


@dataclass(frozen=True)
class OwnerCall(WordCall):
    owner: str
    nominal: str
    mode: str

    @property
    def owned_formals(self):
        return (self.owner,)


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
        Read-only bytes use their separate checked binding plan. Instances and
        owner transitions retain their own gates; this grants no host authority.
        """
        return cls(path, interface, output_directory, experimental_word_outcomes=True,
                   source_byte_bindings=True)

    def __init__(self, path, interface, output_directory=None, *, experimental_word_outcomes=False,
                 experimental_byte_views=False, source_byte_bindings=False):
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
        self.experimental_byte_views = experimental_byte_views
        self.source_byte_bindings = source_byte_bindings
        self.names = {p['name'] for p in interface['procedures']}
        self.import_path = os.path.relpath(self.path, output_directory or Path.cwd())
        if any(c.isspace() or c in '#"' for c in self.import_path):
            raise ValueError('output location cannot produce a single-token Core library import')

    def bind(self, name, parameters, singletons=(None, None), *, _require_retained_inputs=False):
        proc = next((p for p in self.interface['procedures'] if p['name'] == name), None)
        if proc is None:
            raise ValueError(f'{name}: no public Core procedure with this name')
        if name == 'surface_export':
            raise ValueError('surface_export is reserved for the generated entry')
        if any(proc[k] for k in ('params', 'keyParams', 'orderParams')):
            raise ValueError(f'{name}: generic Core calls require a separate profile')
        formals = proc['formals']
        if any(f['ty'] != {'kind': 'word'} or borrowed(f) for f in formals):
            raise ValueError(f'{name}: only ordinary word formals are admitted')
        live = [f for f in formals if f['entry']]
        if set(parameters) != {f['name'] for f in live} or len(parameters) != len(live):
            raise ValueError(f'{name}: input names must match the live Core formals exactly')
        # Direct word calls receive distinct value snapshots. The existing
        # emitter restores any vacant temporary before payload guards. Owner
        # projections deliberately keep their separate, narrower admission.
        if _require_retained_inputs and any(not f['ok'] or not f['err'] for f in live):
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

    def bind_outcome(self, name, parameters, success_count, error_count):
        """Internal ordinary-word profile; declarations remain Core's authority."""
        if not self.experimental_word_outcomes:
            raise ValueError('structured word outcomes require the internal provider option')
        if not all(type(n) is int and 0 <= n <= 3 for n in (success_count, error_count)):
            raise ValueError('structured word payloads require zero to three fields per exit')
        proc = next((p for p in self.interface['procedures'] if p['name'] == name), None)
        if proc is None or name == 'surface_export':
            raise ValueError(f'{name}: requires an unreserved public Core procedure')
        if any(proc[k] for k in ('params', 'keyParams', 'orderParams')):
            raise ValueError(f'{name}: generic Core calls require a separate profile')
        formals = proc['formals']
        if any(f['ty'] != {'kind': 'word'} or borrowed(f) for f in formals):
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
                           tuple((f['entry'], f['ok'], f['err']) for f in formals))

    def bind_byte_outcome(self, name, parameters, readonly_input, success_count, error_count):
        """Internal synchronous root; output planning cannot grant view authority."""
        if not (self.experimental_byte_views or self.source_byte_bindings):
            raise ValueError('byte views require the internal provider option')
        proc = next((p for p in self.interface['procedures'] if p['name'] == name), None)
        if proc is None:
            raise ValueError(f'{name}: no public Core procedure with this name')
        views = [f for f in proc['formals'] if f['ty'] != {'kind':'word'}]
        if len(views) != 1:
            raise ValueError(f'{name}: requires one read-only byte input')
        view, = views
        if (view['name'] != readonly_input or view['ty'] != {'kind':'bytes'} or borrowed(view) or
                tuple(view[k] for k in ('entry','ok','err')) != (True,True,True)):
            raise ValueError(f'{name}: byte input must retain its unborrowed read-only root on both exits')
        # Reuse exact ordinary-word arity/order validation only after independently
        # validating the view. The checked Core declaration remains unchanged.
        scalar = {**proc, 'formals':[{**f,'ty':{'kind':'word'}} if f is view else f for f in proc['formals']]}
        words = CoreLibrary(self.path,{**self.interface,'procedures':[scalar]},
                            experimental_word_outcomes=True)
        plan = words.bind_outcome(name,parameters,success_count,error_count)
        return replace(plan,readonly_inputs=(view['name'],))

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
        proc = next((p for p in self.interface['procedures'] if p['name'] == name), None)
        if proc is None:
            raise ValueError(f'{name}: no public Core procedure with this name')
        owners = [f for f in proc['formals'] if f['ty'] != {'kind': 'word'}]
        if len(owners) != 1 or owners[0]['ty'] != ty or borrowed(owners[0]):
            raise ValueError(f'{name}: requires exactly one unborrowed {nominal} formal')
        owner = owners[0]
        expected = {'acquire': (False, True, False), 'edit': (True, True, True), 'take': (True, False, False)}[mode]
        if tuple(owner[k] for k in ('entry', 'ok', 'err')) != expected:
            raise ValueError(f'{name}: owner occupancy does not match {mode}')
        if mode != 'acquire' and parameters.count(owner_input) != 1:
            raise ValueError(f'{name}: declare the owner input exactly once')
        # Reuse the word-only admission for the remaining scalar formals.
        scalar = {**proc, 'formals': [f for f in proc['formals'] if f is not owner]}
        view = CoreLibrary(self.path, {**self.interface, 'procedures': [scalar]})
        words = view.bind(name, [p for p in parameters if p != owner_input], singletons,
                          _require_retained_inputs=require_retained_inputs)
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
        proc = next((p for p in self.interface['procedures'] if p['name'] == name), None)
        if proc is None:
            raise ValueError(f'{name}: no public Core procedure with this name')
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
        scalar = {**proc, 'formals': [f for f in proc['formals'] if f not in owners]}
        view = CoreLibrary(self.path, {**self.interface, 'procedures': [scalar]})
        words = view.bind(name, [p for p in parameters if p != owner_input], singletons,
                          _require_retained_inputs=True)
        if any(kind is None and field is not None for kind, field in
               zip(scalar_kinds, (words.success, words.error))):
            raise ValueError(f'{name}: returned scalar words require explicit outcome payloads')
        return TransitionCall(name, tuple(owner['name'] if p == owner_input else p for p in parameters),
            tuple(f['name'] for f in proc['formals']), words.success, words.error,
            tuple((f['entry'], f['ok'], f['err']) for f in proc['formals']), words.constants,
            owner['name'], nominal, 'transition', returned['name'], output_nominal, retained_error)
