// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::collections::HashMap;
use std::convert::TryInto;
use std::fs::{File, OpenOptions};
use std::io::{self, ErrorKind, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::path::Path;
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::Mutex;

#[repr(C)]
struct PollFd {
    fd: i32,
    events: i16,
    revents: i16,
}

#[cfg(target_os = "macos")]
type NFds = u32;
#[cfg(target_os = "linux")]
type NFds = usize;

extern "C" {
    fn flock(fd: i32, op: i32) -> i32;
    fn fsync(fd: i32) -> i32;
    fn poll(fds: *mut PollFd, nfds: NFds, timeout: i32) -> i32;
}

// File::sync_all on Darwin can request F_FULLFSYNC. Use the same fsync on
// both platforms and for both the journal and its containing directory.
fn sync(file: &File) -> io::Result<()> {
    loop {
        if unsafe { fsync(file.as_raw_fd()) } == 0 { return Ok(()); }
        let e = io::Error::last_os_error();
        if e.kind() != ErrorKind::Interrupted { return Err(e); }
    }
}

const MAX_BODY: usize = 2 * u16::MAX as usize;
const RUN: u8 = 0;
const STOP: u8 = 1;
const FAILED: u8 = 2;

const CRC: [u32; 256] = {
    let mut table = [0; 256];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u32;
        let mut j = 0;
        while j < 8 {
            c = (c >> 1) ^ (0xedb88320 * (c & 1));
            j += 1;
        }
        table[i] = c;
        i += 1;
    }
    table
};

fn crc(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(!0u32, |c, b| (c >> 8) ^ CRC[(c as u8 ^ b) as usize])
}

struct Header {
    op: u8,
    key_end: usize,
    end: usize,
}

impl Header {
    // Reserve [8..16] in the request scratch for the journal complement.
    fn parse(bytes: &[u8]) -> Option<Self> {
        let op = bytes[3];
        let key = u16::from_le_bytes([bytes[4], bytes[5]]) as usize;
        let value = u16::from_le_bytes([bytes[6], bytes[7]]) as usize;
        if &bytes[..3] != b"VK\x01" || !(1..=4).contains(&op)
            || (op != 2 && value != 0) || (op == 4 && key != 0) {
            return None;
        }
        Some(Self { op, key_end: 16 + key, end: 16 + key + value })
    }
}

struct Row {
    revision: u64,
    value: Vec<u8>,
}

struct Store {
    rows: HashMap<String, Row>,
    revision: u64,
    file: File,
}

impl Store {
    fn open(path: &Path) -> io::Result<Self> {
        let file = OpenOptions::new().read(true).write(true).create(true).open(path)?;
        if unsafe { flock(file.as_raw_fd(), 2 | 4) } != 0 { // LOCK_EX | LOCK_NB
            return Err(io::Error::last_os_error());
        }
        sync(&file)?;
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        sync(&File::open(parent)?)?;
        let mut db = Self { file, rows: HashMap::new(), revision: 0 };
        db.replay()?;
        Ok(db)
    }

    fn apply(&mut self, op: u8, key: &str, value: &[u8]) {
        self.revision += 1;
        if op == 3 {
            self.rows.remove(key);
        } else if let Some(row) = self.rows.get_mut(key) {
            row.revision = self.revision;
            row.value.clear();
            row.value.extend_from_slice(value);
        } else {
            self.rows.insert(key.to_owned(), Row { revision: self.revision, value: value.to_vec() });
        }
    }

    fn replay(&mut self) -> io::Result<()> {
        let mut log = vec![0; 20 + MAX_BODY];
        let length = self.file.metadata()?.len();
        let mut offset = 0;
        while length - offset >= 16 {
            self.file.read_exact(&mut log[..16])?;
            let h = Header::parse(&log).ok_or(ErrorKind::InvalidData)?;
            if !matches!(h.op, 2 | 3) || !(0..8).all(|i| log[8+i] == !log[i]) {
                return Err(ErrorKind::InvalidData.into());
            }
            let size = h.end + 4;
            if length - offset < size as u64 { break; }
            self.file.read_exact(&mut log[16..size])?;
            let expected = u32::from_le_bytes(log[h.end..size].try_into().unwrap());
            let key = std::str::from_utf8(&log[16..h.key_end]).map_err(|_| ErrorKind::InvalidData)?;
            if crc(&log[..h.end]) != expected || (h.op == 3 && !self.rows.contains_key(key)) {
                return Err(ErrorKind::InvalidData.into());
            }
            self.apply(h.op, key, &log[h.key_end..h.end]);
            offset += size as u64;
        }
        if length != offset {
            self.file.set_len(offset)?;
            self.file.seek(SeekFrom::Start(offset))?;
            sync(&self.file)?;
        }
        Ok(())
    }

    fn request(&mut self, h: &Header, key: &str, log: &[u8], out: &mut [u8])
        -> io::Result<(u16, usize, u64)> {
        if h.op == 1 {
            return Ok(match self.rows.get(key) {
                None => (1, 0, 0),
                Some(row) => {
                    let size = row.value.len();
                    out[..size].copy_from_slice(&row.value);
                    (0, size, row.revision)
                }
            });
        }
        if h.op == 3 && !self.rows.contains_key(key) { return Ok((1, 0, 0)); }
        self.file.write_all(&log[..h.end+4])?;
        sync(&self.file)?;
        self.apply(h.op, key, &log[h.key_end..h.end]);
        Ok((0, 0, self.revision))
    }
}

struct Server {
    listener: TcpListener,
    store: Mutex<Store>,
    state: AtomicU8,
}

impl Server {
    fn running(&self) -> bool { self.state.load(Ordering::Acquire) == RUN }

    fn ready(&self, fd: i32) -> io::Result<bool> {
        let mut p = PollFd { fd, events: 1, revents: 0 }; // POLLIN
        while self.running() {
            match unsafe { poll(&mut p, 1, 100) } {
                0 => (),
                -1 => {
                    let e = io::Error::last_os_error();
                    if e.kind() != ErrorKind::Interrupted { return Err(e); }
                }
                _ => return Ok(true),
            }
        }
        Ok(false)
    }

    fn read(&self, socket: &mut TcpStream, mut dst: &mut [u8]) -> io::Result<bool> {
        while !dst.is_empty() {
            if !self.ready(socket.as_raw_fd())? { return Ok(false); }
            match socket.read(dst) {
                Ok(0) => return Ok(false),
                Ok(n) => dst = &mut dst[n..],
                Err(e) if e.kind() == ErrorKind::Interrupted => (),
                Err(e) => return Err(e),
            }
        }
        Ok(true)
    }

    fn serve(&self, mut socket: TcpStream, log: &mut [u8], reply: &mut [u8]) -> io::Result<()> {
        socket.set_nonblocking(false)?;
        let bad = [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        while self.read(&mut socket, &mut log[..8])? {
            let Some(h) = Header::parse(log) else { return socket.write_all(&bad); };
            if !self.read(&mut socket, &mut log[16..h.end])? { break; }
            if matches!(h.op, 2 | 3) {
                for i in 0..8 { log[8+i] = !log[i]; }
                let checksum = crc(&log[..h.end]);
                log[h.end..h.end+4].copy_from_slice(&checksum.to_le_bytes());
            }
            let Ok(key) = std::str::from_utf8(&log[16..h.key_end]) else {
                return socket.write_all(&bad);
            };
            let (status, size, revision) = {
                let mut store = self.store.lock().unwrap();
                if !self.running() { break; }
                if h.op == 4 {
                    self.state.fetch_max(STOP, Ordering::AcqRel);
                    (0, 0, 0)
                } else {
                    store.request(&h, key, log, &mut reply[12..]).unwrap_or_else(|e| {
                        self.state.store(FAILED, Ordering::Release);
                        eprintln!("journal: {e}");
                        (3, 0, 0)
                    })
                }
            };
            reply[..2].copy_from_slice(&status.to_le_bytes());
            reply[2..4].copy_from_slice(&(size as u16).to_le_bytes());
            reply[4..12].copy_from_slice(&revision.to_le_bytes());
            socket.write_all(&reply[..12+size])?;
        }
        Ok(())
    }

    fn worker(&self) {
        let mut log = vec![0; 20 + MAX_BODY];
        let mut out = vec![0; 12 + u16::MAX as usize];
        loop {
            let result = match self.ready(self.listener.as_raw_fd()) {
                Ok(true) => self.listener.accept(),
                Ok(false) => break,
                Err(e) => Err(e),
            };
            match result {
                Ok((socket, _)) => { let _ = self.serve(socket, &mut log, &mut out); }
                Err(e) if matches!(e.kind(), ErrorKind::Interrupted | ErrorKind::WouldBlock | ErrorKind::ConnectionAborted) => (),
                Err(e) => {
                    self.state.store(FAILED, Ordering::Release);
                    eprintln!("listener: {e}");
                    break;
                }
            }
        }
    }
}

fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args_os().collect();
    let number = |i: usize| args[i].to_str().filter(|s| s.bytes().all(|c| c.is_ascii_digit()))
        .and_then(|s| s.parse::<usize>().ok()).ok_or(ErrorKind::InvalidInput);
    if args.len() != 4 { return Err(ErrorKind::InvalidInput.into()); }
    let (port, workers) = (number(2)?, number(3)?);
    if port > u16::MAX as usize || workers == 0 { return Err(ErrorKind::InvalidInput.into()); }
    let store = Mutex::new(Store::open(Path::new(&args[1]))?);
    let listener = TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, port as u16))?;
    listener.set_nonblocking(true)?;
    let server = Server { store, listener, state: AtomicU8::new(RUN) };
    println!("{}", server.listener.local_addr()?.port());
    io::stdout().flush()?;
    std::thread::scope(|scope| -> io::Result<()> {
        for _ in 1..workers {
            if let Err(e) = std::thread::Builder::new().spawn_scoped(scope, || server.worker()) {
                server.state.store(FAILED, Ordering::Release);
                return Err(e);
            }
        }
        server.worker();
        Ok(())
    })?;
    if server.state.into_inner() == FAILED { return Err(ErrorKind::Other.into()); }
    Ok(())
}
