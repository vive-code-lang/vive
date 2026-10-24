extern "C" {
    fn resource_finish(fd: u32);
    fn resource_dispose(fd: u32, reason: u32);
    fn resource_abort(fd: u32, reason: u32);
    fn resource_work(result: u32) -> u32;
}

struct Owner<const MUST_FINISH: bool> {
    fd: u32,
    reason: u32,
}

impl<const M: bool> Owner<M> {
    fn finish(self) {
        unsafe { resource_finish(self.fd) };
        std::mem::forget(self);
    }
}

impl<const M: bool> Drop for Owner<M> {
    fn drop(&mut self) {
        unsafe {
            if M {
                resource_abort(self.fd, self.reason);
            } else {
                resource_dispose(self.fd, self.reason);
            }
        }
    }
}

unsafe fn run<const L: bool, const R: bool, const M: bool>(
    fd: u32, choices: *const u8, result: u32,
) -> u32 {
    let mut owner = Some(Owner::<M> { fd, reason: 2 });
    if *choices == 2 || *choices.add(1) == 2 {
        return 2;
    }
    if !(if *choices == 1 { R } else { L }) {
        owner.take().unwrap().finish();
    }
    let out = resource_work(result);
    if let Some(owner) = &mut owner {
        owner.reason = out;
    }
    out
}

#[no_mangle]
pub unsafe extern "C" fn cleanup_mixed(fd: u32, c: *const u8, r: u32) -> u32 {
    run::<true, false, false>(fd, c, r)
}
#[no_mangle]
pub unsafe extern "C" fn cleanup_live(fd: u32, c: *const u8, r: u32) -> u32 {
    run::<true, true, false>(fd, c, r)
}
#[no_mangle]
pub unsafe extern "C" fn cleanup_dead(fd: u32, c: *const u8, r: u32) -> u32 {
    run::<false, false, true>(fd, c, r)
}
