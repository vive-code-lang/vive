use std::cell::RefCell;
use std::sync::mpsc::{Receiver, SyncSender};
use std::thread::JoinHandle;

unsafe extern "C" {
    fn vive_drive(key: u64, result: *mut u64) -> bool;
}

enum Command { Poll(Waker), Release }
enum Turn { Pending, Answered }

struct Host {
    endpoint: Arc<Endpoint>,
    id: u8,
    commands: Receiver<Command>,
    turns: SyncSender<Turn>,
    waker: Option<Waker>,
    waiting: bool,
}

thread_local! {
    static HOST: RefCell<Option<Host>> = const { RefCell::new(None) };
}

fn with_host<T>(f: impl FnOnce(&mut Host) -> T) -> T {
    HOST.with_borrow_mut(|slot| f(slot.as_mut().unwrap()))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn vc_acquire(key: u64, id: *mut u64) -> bool {
    with_host(|host| {
        assert_eq!(key, u64::from(host.id));
        unsafe { id.write(key) };
        true
    })
}

#[unsafe(no_mangle)]
extern "C" fn vc_submit(id: u64) -> bool {
    with_host(|host| {
        assert_eq!(id, u64::from(host.id));
        assert_eq!(host.endpoint.socket.send(&[host.id]).unwrap(), 1);
        true
    })
}

#[unsafe(no_mangle)]
extern "C" fn vc_wait_for_poll(_: u64) -> bool {
    with_host(|host| {
        // After EAGAIN the checked observe call has restored PendingClose.
        if host.waiting { host.turns.send(Turn::Pending).unwrap(); }
        let Command::Poll(waker) = host.commands.recv().unwrap() else {
            panic!("release arrived before an answer")
        };
        host.waker = Some(waker);
        true
    })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn vc_observe(id: u64, answer: *mut u64) -> bool {
    with_host(|host| {
        assert_eq!(id, u64::from(host.id));
        let mut waiter = host.endpoint.waiter.lock().unwrap();
        let mut byte = [0];
        match host.endpoint.socket.recv(&mut byte) {
            Ok(1) => {
                waiter.take();
                unsafe { answer.write(u64::from(byte[0])) };
                true
            }
            Err(e) if e.kind() == WouldBlock => {
                *waiter = host.waker.take();
                host.waiting = true;
                false
            }
            result => panic!("unexpected socket result {result:?}"),
        }
    })
}

#[unsafe(no_mangle)]
extern "C" fn vc_wait_for_release(_: u64) -> bool {
    with_host(|host| {
        // drive still owns AnsweredClose during this call.
        host.turns.send(Turn::Answered).unwrap();
        assert!(matches!(host.commands.recv().unwrap(), Command::Release));
        true
    })
}

#[unsafe(no_mangle)]
extern "C" fn vc_release(id: u64) -> bool {
    with_host(|host| {
        assert_eq!(id, u64::from(host.id));
        assert_eq!(host.endpoint.socket.send(&[host.id | RELEASE_MARK]).unwrap(), 1);
        true
    })
}

struct Worker {
    commands: SyncSender<Command>,
    turns: Receiver<Turn>,
    join: JoinHandle<u8>,
}

impl Worker {
    fn spawn(endpoint: Arc<Endpoint>, id: u8) -> Self {
        let (commands, receive) = sync_channel(1);
        let (send, turns) = sync_channel(1);
        let join = std::thread::spawn(move || {
            HOST.set(Some(Host { endpoint, id, commands: receive, turns: send,
                                 waker: None, waiting: false }));
            let mut result = u64::MAX;
            assert!(unsafe { vive_drive(u64::from(id), &mut result) });
            u8::try_from(result).unwrap()
        });
        Self { commands, turns, join }
    }
}

struct Close {
    endpoint: Arc<Endpoint>,
    id: u8,
    worker: Option<Worker>,
}

impl Close {
    fn new(endpoint: Arc<Endpoint>, id: u8) -> Self {
        Self { endpoint, id, worker: None }
    }
}

struct Held(Worker);

impl Held {
    fn release(self) -> u8 {
        self.0.commands.send(Command::Release).unwrap();
        self.0.join.join().unwrap()
    }
}

impl Future for Close {
    type Output = Held;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Held> {
        let this = &mut *self;
        let worker = this.worker.get_or_insert_with(|| Worker::spawn(this.endpoint.clone(), this.id));
        worker.commands.send(Command::Poll(cx.waker().clone())).unwrap();
        match worker.turns.recv().unwrap() {
            Turn::Pending => Poll::Pending,
            Turn::Answered => Poll::Ready(Held(this.worker.take().unwrap())),
        }
    }
}

fn early_release_control() {
    let (endpoint, peer) = pair();
    let wakes = Arc::new(Wakes::default());
    let mut job = Box::pin(Close::new(endpoint.clone(), TICKET));
    assert!(poll(&mut job, &wakes).is_pending());
    assert_eq!(take(&peer), Some(TICKET));
    reply(&endpoint, &peer, 0);
    let held = answered(&mut job, &wakes);
    assert_eq!(take(&peer), Some(TICKET | RELEASE_MARK));
    assert_eq!(held.release(), 0);
    assert_eq!(take(&peer), None);
    println!("admitted mutation: peer saw terminal release before cleanup permission");
}
