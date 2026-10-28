"""Independent product-state model of one prospective correlated owned read.

This is test code, not Surface lowering, an OS adapter or a native safety proof.
It deliberately does not read fixture shapes or import either compiler.
"""
from dataclasses import asdict, dataclass

MAX_GENERATION = (1 << 63) - 1
MUTATIONS = {
    'ack-releases-backing', 'target-recycles-identity', 'ignore-origin',
    'ignore-slot', 'ignore-generation', 'ignore-kind', 'accept-unverified-terminal',
    'wrap-generation', 'drop-observation-releases-duty', 'device-write-without-grant',
}


@dataclass
class Operation:
    generation: int = 1
    value: int = 11
    returns: int = 0
    queued: bool = False
    target_due: bool = False
    ack_due: bool = False
    cancellation: str = 'none'
    identity: str = 'ready'
    buffer_at: str = 'caller'
    device_access: bool = False
    observer: bool = True
    responsible: str = 'caller'
    mutation: str | None = None

    def __post_init__(self):
        if not 0 <= self.generation <= MAX_GENERATION: raise ValueError('generation out of range')
        if self.mutation is not None and self.mutation not in MUTATIONS: raise ValueError('unknown mutation')

    def snapshot(self):
        result = asdict(self); result.pop('mutation')
        return result

    def matches(self, kind, receipt):
        required = dict(origin='adapter-A', slot=0, generation=self.generation, kind=kind)
        return all(self.mutation == 'ignore-'+key or receipt.get(key) == value
                   for key, value in required.items())

    def apply(self, event, args):
        """Return event admission and a notice; refused events preserve all state."""
        if event == 'queue':
            if self.identity != 'ready' or self.buffer_at != self.responsible or not args.get('budget_available', True):
                return False, None
            self.queued = True; self.identity = 'held'; self.buffer_at = 'operation'
        elif event == 'submit':
            if not self.queued: return False, None
            self.queued = False; self.target_due = True; self.device_access = True
        elif event in ('submit_refuse', 'withdraw'):
            if not self.queued: return False, None
            self.queued = False; self.identity = 'ready'; self.buffer_at = self.responsible
        elif event in ('cancel', 'cancel_refuse'):
            if not self.target_due or self.cancellation != 'none': return False, None
            if event == 'cancel': self.ack_due = True; self.cancellation = 'requested'
        elif event == 'ack':
            if not self.ack_due or not self.matches('ack', args): return False, None
            self.ack_due = False
            if self.target_due:
                self.cancellation = 'acknowledged'
                if self.mutation == 'ack-releases-backing':
                    self.buffer_at = self.responsible; self.device_access = False
            else:
                self.identity = 'settled'; self.cancellation = 'settled'
        elif event == 'target':
            if not self.target_due or not self.matches('target', args): return False, None
            if not args.get('quiescent', False) and self.mutation != 'accept-unverified-terminal': return False, None
            self.target_due = False; self.device_access = False
            self.buffer_at = self.responsible; self.returns += 1
            if not self.ack_due: self.identity = 'settled'; self.cancellation = 'settled'
            elif self.mutation == 'target-recycles-identity': self.identity = 'ready'
        elif event == 'write_device':
            if not self.device_access and self.mutation != 'device-write-without-grant': return False, None
            self.value = args['value_to_write']
        elif event == 'write_caller':
            if self.buffer_at != 'caller' or self.device_access: return False, None
            self.value = args['value_to_write']
        elif event == 'drop_observer':
            if self.identity != 'held': return False, None
            self.observer = False
            if self.mutation == 'drop-observation-releases-duty':
                self.target_due = self.ack_due = self.device_access = False
                self.identity = 'ready'; self.buffer_at = self.responsible
        elif event == 'transfer':
            if self.identity != 'held' or self.responsible != 'caller' or args.get('receiver') != 'supervisor-A':
                return False, None
            self.responsible = 'supervisor-A'
        elif event == 'deadline':
            return True, 'unresolved' if self.identity == 'held' else 'settled'
        elif event == 'exit_pending_scope':
            if self.identity == 'held' and self.responsible == 'caller': return False, None
        elif event == 'recycle':
            if self.identity != 'settled' or self.target_due or self.ack_due or self.queued: return False, None
            if self.generation == MAX_GENERATION and self.mutation != 'wrap-generation':
                self.identity = 'retired'
            else:
                self.generation = 0 if self.generation == MAX_GENERATION else self.generation + 1
                self.identity = 'ready'; self.cancellation = 'none'
        else: raise ValueError('unknown event: '+event)
        return True, None
