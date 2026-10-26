use std::cell::RefCell;
use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::os::unix::net::UnixStream;
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};

#[derive(Clone, Copy, PartialEq)]
enum Stage { Waiting, Selected, Finished }
#[derive(Clone, Copy)]
enum Input { Byte, Eof, BadRead, Missing, Socket }
type Plan = (Stage, Input);

#[derive(Default)]
struct Trace {
    plans: Vec<Plan>,
    fds: Vec<RawFd>,
    overlap: bool,
    requests: Vec<(usize, bool)>,
    joins: Vec<usize>,
}
thread_local! { static TRACE: RefCell<Trace> = RefCell::default(); }

#[derive(Default)]
struct Progress { select: bool, finish: bool, cancel: bool, selected: bool, read_done: bool, finished: bool }
type Gate = Arc<(Mutex<Progress>, Condvar)>;
type ReadResult = io::Result<(u64, u64)>;

struct Job { serial: usize, fd: RawFd, gate: Gate, peer: Option<UnixStream>, worker: JoinHandle<ReadResult> }

fn read_worker(mut file: File, gate: Gate) -> ReadResult {
    let (lock, wake) = &*gate;
    let state = lock.lock().unwrap();
    let mut state = wake.wait_while(state, |s| !s.select).unwrap();
    let cancelled = state.cancel;
    state.selected = true;
    wake.notify_all();
    drop(state);
    let result = if cancelled { Ok((1, 0)) } else {
        let mut byte = [0];
        file.read(&mut byte).map(|n| if n == 0 { (2, 0) } else { (0, byte[0].into()) })
    };
    let mut state = lock.lock().unwrap();
    state.read_done = true;
    let mut state = wake.wait_while(state, |s| !s.finish).unwrap();
    drop(file);
    state.finished = true;
    wake.notify_all();
    result
}

fn fd_open(fd: RawFd) -> bool { std::fs::metadata(format!("/proc/self/fd/{fd}")).is_ok() }

fn open_input(key: u64, input: Input) -> io::Result<(File, Option<UnixStream>)> {
    if matches!(input, Input::Socket) {
        let (reader, writer) = UnixStream::pair()?;
        return Ok((File::from(OwnedFd::from(reader)), Some(writer)));
    }
    let path = std::fs::canonicalize(std::env::args_os().nth(1).unwrap())?;
    let source = match input {
        Input::Missing => path.with_extension("absent"),
        Input::BadRead => path.parent().unwrap().to_owned(),
        _ => path,
    };
    let mut file = File::open(source)?;
    if !matches!(input, Input::BadRead) {
        let offset = if matches!(input, Input::Eof) { 100 } else { key };
        file.seek(SeekFrom::Start(offset))?;
    }
    Ok((file, None))
}

#[no_mangle]
unsafe extern "C" fn vw_start(key: u64, out: *mut u64) -> bool {
    let (stage, input) = TRACE.with(|t| t.borrow().plans[key as usize]);
    let Ok((file, peer)) = open_input(key, input) else { return false };
    let fd = file.as_raw_fd();
    let gate = Arc::new((Mutex::new(Progress {
        select: stage != Stage::Waiting, finish: stage == Stage::Finished, ..Progress::default()
    }), Condvar::new()));
    let owned = gate.clone();
    let Ok(worker) = thread::Builder::new().spawn(move || read_worker(file, owned)) else { return false };
    let (lock, wake) = &*gate;
    let state = lock.lock().unwrap();
    drop(wake.wait_while(state, |s| match stage {
        Stage::Waiting => false, Stage::Selected => !s.selected, Stage::Finished => !s.finished,
    }).unwrap());
    let serial = TRACE.with(|t| {
        let mut t = t.borrow_mut();
        t.overlap |= fd_open(fd) && t.fds.iter().any(|&other| other != fd && fd_open(other));
        t.fds.push(fd);
        t.fds.len() - 1
    });
    *out = Box::into_raw(Box::new(Job { serial, fd, gate, peer, worker })) as usize as u64;
    true
}

#[no_mangle]
unsafe extern "C" fn vw_cancel(handle: u64) -> bool {
    let job = &*(handle as usize as *const Job);
    let mut state = job.gate.0.lock().unwrap();
    let accepted = !state.finished;
    if accepted {
        assert!(fd_open(job.fd));
        if job.peer.is_some() { assert!(state.selected && !state.read_done); }
        state.cancel = true;
    }
    TRACE.with(|t| t.borrow_mut().requests.push((job.serial, accepted)));
    accepted
}

#[no_mangle]
unsafe extern "C" fn vw_join(handle: u64, kind: *mut u64, value: *mut u64) -> bool {
    let mut job = Box::from_raw(handle as usize as *mut Job);
    if let Some(peer) = job.peer.as_mut() { peer.write_all(&[71]).unwrap(); }
    {
        let mut state = job.gate.0.lock().unwrap();
        state.select = true;
        state.finish = true;
        job.gate.1.notify_all();
    }
    let result = job.worker.join().unwrap();
    assert!(job.gate.0.lock().unwrap().finished);
    TRACE.with(|t| t.borrow_mut().joins.push(job.serial));
    match result {
        Ok((tag, byte)) => { *kind = tag; *value = byte; true }
        Err(_) => false,
    }
}

extern "C" {
    fn vive_read_jobs(a: u64, b: u64, k: *mut u64, v: *mut u64, l: *mut u64, w: *mut u64) -> bool;
}

fn case(name: &str, plans: [Plan; 2], second: u64, result: Option<[u64; 4]>, ack: Option<bool>, acquired: usize) {
    TRACE.with(|t| *t.borrow_mut() = Trace { plans: plans.to_vec(), ..Trace::default() });
    let mut output = [0xdecafbad; 4];
    let [k, v, l, w] = &mut output;
    let ok = unsafe { vive_read_jobs(0, second, k, v, l, w) };
    assert_eq!(ok, result.is_some());
    assert_eq!(output, result.unwrap_or([0xdecafbad; 4]));
    TRACE.with(|t| {
        let t = t.borrow();
        assert_eq!(t.requests, ack.into_iter().map(|a| (0, a)).collect::<Vec<_>>());
        let mut joined = t.joins.clone();
        joined.sort_unstable();
        assert_eq!(joined, (0..acquired).collect::<Vec<_>>());
        assert_eq!(t.fds.len(), acquired);
        assert_eq!(t.overlap, acquired == 2 && plans[0].0 != Stage::Finished && plans[second as usize].0 != Stage::Finished);
        assert!(t.fds.iter().all(|&fd| !fd_open(fd)));
        println!("{name}: result={result:?} requests={:?} joins={:?} overlapping_files={}", t.requests, t.joins, t.overlap);
    });
}

fn main() {
    use Input::*;
    use Stage::*;
    let wait = (Waiting, Byte);
    let done = Some([0, 11, 0, 23]);
    case("cancel before read", [wait, wait], 1, Some([1, 0, 0, 23]), Some(true), 2);
    case("read before cancel", [(Selected, Byte), wait], 1, done, Some(true), 2);
    case("selected socket awaiting its byte", [(Selected, Socket), wait], 1, Some([0, 71, 0, 23]), Some(true), 2);
    case("already finished", [(Finished, Byte), wait], 1, done, Some(false), 2);
    case("same request key", [wait, wait], 0, Some([1, 0, 0, 11]), Some(true), 2);
    case("finished at EOF", [(Finished, Eof), wait], 1, Some([2, 0, 0, 23]), Some(false), 2);
    case("first read error", [(Selected, BadRead), wait], 1, None, Some(true), 2);
    case("second read error", [wait, (Waiting, BadRead)], 1, None, Some(true), 2);
    case("second open error", [wait, (Waiting, Missing)], 1, None, Some(true), 1);
    case("first open error", [(Waiting, Missing), wait], 1, None, None, 0);
    println!("10 deterministic worker schedules passed, including the socket read and sibling failures");
}
