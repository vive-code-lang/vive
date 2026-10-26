use std::cell::Cell;

thread_local! { static ACQUIRED: Cell<u64> = const { Cell::new(0) }; }

extern "C" {
    fn __real_vf_open(start: u64, count: u64, out: *mut u64) -> bool;
    #[cfg(lossy_admitted)]
    fn vive_lost(start: u64, count: u64, out: *mut u64) -> bool;
    fn vive_direct(start: u64, count: u64, out: *mut u64) -> bool;
    fn vive_layered(start: u64, count: u64, out: *mut u64) -> bool;
    fn vive_readback(start: u64, count: u64, out: *mut u64) -> bool;
    fn vive_consumed(start: u64, count: u64, out: *mut u64) -> bool;
}

// Record the handle outside Vive so the observer can reclaim it after measuring a leak.
#[no_mangle]
unsafe extern "C" fn __wrap_vf_open(start: u64, count: u64, out: *mut u64) -> bool {
    let ok = __real_vf_open(start, count, out);
    ACQUIRED.with(|h| h.set(if ok { *out } else { 0 }));
    ok
}

pub fn observe() {
    type Client = unsafe extern "C" fn(u64, u64, *mut u64) -> bool;
    let clients: &[(&str, Client)] = &[
        #[cfg(lossy_admitted)]
        ("lost", vive_lost),
        ("direct", vive_direct), ("layered", vive_layered), ("consumed", vive_consumed), ("readback", vive_readback),
    ];
    println!("client\tcase\tok\tanswer\topened\tdestroyed_at_return\tfd_live_at_return\tdestroyed_after_observer");
    for &(name, client) in clients {
        for mode in ["normal", "refused_open", "retaining_close", "consumed_close_error"] {
            TRACE.with(|s| *s.borrow_mut() = Trace {
                retain: mode == "retaining_close", fail_open: usize::from(mode == "refused_open"),
                fail_destroy: usize::from(mode == "consumed_close_error"), ..Trace::default()
            });
            let mut answer = 919191;
            let ok = unsafe { client(0, 1, &mut answer) };
            let success_word = if name == "readback" {
                if mode == "retaining_close" { 11 } else { 0 }
            } else { 73 };
            assert_eq!(answer, if ok { success_word } else { 919191 });
            let (opened, destroyed, live) = TRACE.with(|s| {
                let t = s.borrow();
                (t.fds.len(), t.destroys, t.fds.iter().filter(|fd| fd_open(**fd)).count())
            });
            let expected = mode != "refused_open" && !(mode == "retaining_close" && name != "consumed" && name != "readback")
                && !(mode == "consumed_close_error" && name == "consumed");
            assert_eq!((ok, opened), (expected, usize::from(mode != "refused_open")));
            assert_eq!(opened, destroyed + live);
            if name != "lost" || mode != "retaining_close" {
                assert_eq!(live, 0);
            }
            if live != 0 {
                assert!(unsafe { vf_destroy(ACQUIRED.with(Cell::get)) });
            }
            let after = TRACE.with(|s| {
                let t = s.borrow();
                assert!(t.fds.iter().all(|fd| !fd_open(*fd)));
                t.destroys
            });
            assert_eq!(opened, after);
            println!("{name}\t{mode}\t{ok}\t{answer}\t{opened}\t{destroyed}\t{live}\t{after}");
        }
    }
}
