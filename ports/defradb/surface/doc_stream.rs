#[repr(u64)]
pub(super) enum Event {
    Row,
    PullError,
    End,
    Close,
    Drop,
}

pub(super) enum Action {
    Keep,
    CloseThenRelease,
    ReleaseNow,
}

unsafe extern "C" {
    fn vive_doc_stream_action(event: u64, has_inner: u64, output: *mut u64) -> bool;
}

pub(super) fn action(event: Event, has_inner: bool) -> Action {
    let mut output = 0;
    // Every typed event and presence flag is in the checked export's domain.
    let ok = unsafe { vive_doc_stream_action(event as u64, has_inner.into(), &mut output) };
    match (ok, output) {
        (true, 0) => Action::Keep,
        (true, 1) => Action::CloseThenRelease,
        (true, 2) => Action::ReleaseNow,
        _ => unreachable!("the checked policy covers every typed stream event"),
    }
}
