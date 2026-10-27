use std::future::Future;
use std::io::ErrorKind::WouldBlock;
use std::os::unix::net::UnixDatagram;
use std::pin::Pin;
use std::sync::{Arc, Mutex, atomic::{AtomicUsize, Ordering::SeqCst}, mpsc::sync_channel};
use std::task::{Context, Poll, Wake, Waker};

struct Endpoint {
    socket: UnixDatagram,
    waiter: Mutex<Option<Waker>>,
}

struct Close {
    endpoint: Arc<Endpoint>,
    id: u8,
    submitted: bool,
}

const TICKET: u8 = 19;
const RELEASE_MARK: u8 = 0x80;

struct Held {
    endpoint: Arc<Endpoint>,
    id: u8,
    answer: u8,
}

impl Held {
    fn release(self) -> u8 {
        assert_eq!(self.endpoint.socket.send(&[self.id | RELEASE_MARK]).unwrap(), 1);
        self.answer
    }
}

impl Future for Close {
    type Output = Held;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Held> {
        if !self.submitted {
            assert_eq!(self.endpoint.socket.send(&[self.id]).unwrap(), 1);
            self.submitted = true;
        }
        let mut registration = self.endpoint.waiter.lock().unwrap();
        let mut reply = [0; 1];
        match self.endpoint.socket.recv(&mut reply) {
            Ok(1) => {
                registration.take();
                Poll::Ready(Held { endpoint: self.endpoint.clone(), id: self.id, answer: reply[0] })
            }
            Err(e) if e.kind() == WouldBlock => {
                *registration = Some(cx.waker().clone());
                Poll::Pending
            }
            other => panic!("unexpected socket result {other:?}"),
        }
    }
}

#[derive(Default)]
struct Wakes(AtomicUsize);
impl Wake for Wakes {
    fn wake(self: Arc<Self>) { self.0.fetch_add(1, SeqCst); }
}
fn poll(job: &mut Pin<Box<Close>>, wakes: &Arc<Wakes>) -> Poll<Held> {
    let waker = Waker::from(wakes.clone());
    job.as_mut().poll(&mut Context::from_waker(&waker))
}
fn answered(job: &mut Pin<Box<Close>>, wakes: &Arc<Wakes>) -> Held {
    match poll(job, wakes) {
        Poll::Ready(held) => held,
        Poll::Pending => panic!("reply was already sent"),
    }
}
fn pair() -> (Arc<Endpoint>, UnixDatagram) {
    let (socket, peer) = UnixDatagram::pair().unwrap();
    socket.set_nonblocking(true).unwrap();
    peer.set_nonblocking(true).unwrap();
    (Arc::new(Endpoint { socket, waiter: Mutex::new(None) }), peer)
}
fn take(peer: &UnixDatagram) -> Option<u8> {
    let mut packet = [0; 1];
    match peer.recv(&mut packet) {
        Ok(1) => Some(packet[0]),
        Err(e) if e.kind() == WouldBlock => None,
        other => panic!("unexpected datagram result {other:?}"),
    }
}
fn reply(endpoint: &Endpoint, peer: &UnixDatagram, answer: u8) {
    let waker = {
        let mut waiter = endpoint.waiter.lock().unwrap();
        assert_eq!(peer.send(&[answer]).unwrap(), 1);
        waiter.take()
    };
    if let Some(w) = waker { w.wake(); }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Handoff { BeforeFirstPoll, AfterPending, ReplyBeforeTransfer, AnswerBeforeTransfer }

enum Residual {
    Pending(Pin<Box<Close>>),
    Answered(Held),
}

fn retain(stage: Handoff, answer: u8) {
    let (endpoint, peer) = pair();
    let (at_boundary, reached) = sync_channel(0);
    let (resume, go) = sync_channel(0);
    let (give, accept) = sync_channel(1);
    let old_wake = Arc::new(Wakes::default());
    let new_wake = Arc::new(Wakes::default());
    let job = Box::pin(Close { endpoint: endpoint.clone(), id: TICKET, submitted: false });
    let wakes = old_wake.clone();
    let worker = std::thread::spawn(move || {
        let mut job = job;
        if stage != Handoff::BeforeFirstPoll { assert!(poll(&mut job, &wakes).is_pending()); }
        at_boundary.send(()).unwrap();
        go.recv().unwrap();
        let residual = if stage == Handoff::AnswerBeforeTransfer {
            Residual::Answered(answered(&mut job, &wakes))
        } else {
            Residual::Pending(job)
        };
        give.send(residual).unwrap();
    });
    reached.recv().unwrap();
    let first = take(&peer);
    assert_eq!(first, (stage != Handoff::BeforeFirstPoll).then_some(TICKET));
    let early_reply = matches!(stage, Handoff::ReplyBeforeTransfer | Handoff::AnswerBeforeTransfer);
    if early_reply { reply(&endpoint, &peer, answer); }
    resume.send(()).unwrap();
    let retained = accept.recv().unwrap();
    worker.join().unwrap();
    let held = match retained {
        Residual::Answered(held) => held,
        Residual::Pending(mut job) => {
            if !early_reply {
                assert!(poll(&mut job, &new_wake).is_pending());
                assert_eq!(take(&peer), (stage == Handoff::BeforeFirstPoll).then_some(TICKET));
                reply(&endpoint, &peer, answer);
            }
            answered(&mut job, &new_wake)
        }
    };
    assert_eq!(take(&peer), None);
    assert_eq!(held.release(), answer);
    assert_eq!(take(&peer), Some(TICKET | RELEASE_MARK));
    assert_eq!(take(&peer), None);
    assert_eq!(old_wake.0.load(SeqCst), usize::from(early_reply));
    assert_eq!(new_wake.0.load(SeqCst), usize::from(!early_reply));
    println!("retain {stage:?} answer={answer} submissions=1 releases=1");
}

fn restart() {
    let (endpoint, peer) = pair();
    let new_job = || Box::pin(Close { endpoint: endpoint.clone(), id: TICKET, submitted: false });
    let wakes = Arc::new(Wakes::default());
    let mut first = new_job();
    assert!(poll(&mut first, &wakes).is_pending());
    assert_eq!(take(&peer), Some(TICKET));
    drop(first);
    let mut retry = new_job();
    assert!(poll(&mut retry, &wakes).is_pending());
    assert_eq!(take(&peer), Some(TICKET));
    assert_eq!(take(&peer), None);
    reply(&endpoint, &peer, 0);
    assert_eq!(answered(&mut retry, &wakes).release(), 0);
    assert_eq!(take(&peer), Some(TICKET | RELEASE_MARK));
    assert_eq!(take(&peer), None);
    println!("restart AfterPending submissions=2 releases=1");
}

fn main() {
    for stage in [Handoff::BeforeFirstPoll, Handoff::AfterPending,
                  Handoff::ReplyBeforeTransfer, Handoff::AnswerBeforeTransfer] {
        for answer in [0, 1] { retain(stage, answer); }
    }
    restart();
}
