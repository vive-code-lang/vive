use std::io::Error;
use std::os::fd::{FromRawFd, OwnedFd, RawFd};

extern "C" {
    fn dup(fd: RawFd) -> RawFd;
}

pub fn fd_open(fd: RawFd) -> bool {
    let copy = unsafe { dup(fd) };
    if copy >= 0 {
        drop(unsafe { OwnedFd::from_raw_fd(copy) });
        return true;
    }
    let error = Error::last_os_error().raw_os_error();
    assert_eq!(unsafe { dup(-1) }, -1);
    assert_eq!(error, Error::last_os_error().raw_os_error());
    false
}
