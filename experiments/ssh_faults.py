"""Controlled fake SSH resources: no network access or cryptographic claims."""
import asyncio


class Fault(Exception):
    pass


class Session:
    def __init__(self, fault, events, live, kind='session'):
        self.fault, self.events, self.live, self.kind = fault, events, live, kind
        self.closed = False
        live.add(kind); events.append('acquire:' + kind)

    async def close(self):
        self.events.append('close-attempt:' + self.kind)
        if self.fault == 'close-timeout' and self.kind == 'session':
            await asyncio.Event().wait()
        if self.fault == 'close-failure' and self.kind == 'session':
            raise Fault('close failed')
        await asyncio.sleep(0)
        self.closed = True; self.live.remove(self.kind)
        self.events.append('close-ok:' + self.kind)

    async def finalize(self):
        try:
            # A separate cleanup task survives the original work cancellation.
            task = asyncio.create_task(self.close())
            await asyncio.wait_for(asyncio.shield(task), 0.02)
            return 'closed-local'
        except (Fault, asyncio.TimeoutError):
            if not task.done():
                task.cancel()
                await asyncio.gather(task, return_exceptions=True)
            self.closed = True; self.live.discard(self.kind)
            self.events.append('abort-local:' + self.kind)
            return 'abort-local-remote-unknown'


async def scenario(fault):
    events, live, resources, cleanup = [], set(), [], []
    outcome = 'ok'
    try:
        if fault == 'connect-failure':
            raise Fault('connect failed before ownership')
        session = Session(fault, events, live); resources.append(session)
        if fault == 'auth-failure':
            raise Fault('authentication failed')
        events.append('authenticated')
        if fault == 'early-return':
            outcome = 'early-return'
        else:
            channel = Session(fault, events, live, 'channel'); resources.append(channel)
            if fault == 'partial-channel-failure':
                # Acquisition implementation owns and cleans partial initialization.
                cleanup.append(await resources.pop().finalize())
                raise Fault('channel initialization failed')
            if fault == 'work-failure':
                raise Fault('remote operation failed')
            if fault == 'cancellation':
                asyncio.current_task().cancel()
                await asyncio.sleep(0)
            events.append('work-ok')
    except Fault as error:
        outcome = str(error)
    except asyncio.CancelledError:
        outcome = 'cancelled'
    finally:
        for resource in reversed(resources):
            cleanup.append(await resource.finalize())
    if any(item != 'closed-local' for item in cleanup) and outcome == 'ok':
        outcome = 'cleanup-error'
    assert not live, (fault, live)
    acquired = [x for x in events if x.startswith('acquire:')]
    attempted = [x for x in events if x.startswith('close-attempt:')]
    assert len(acquired) == len(attempted), (fault, events)
    return dict(scenario=fault, outcome=outcome, local_live_handles=len(live), cleanup=cleanup, events=events)


async def run():
    names = ['normal', 'early-return', 'connect-failure', 'auth-failure', 'partial-channel-failure',
             'work-failure', 'close-failure', 'close-timeout', 'cancellation']
    return [await scenario(name) for name in names]
