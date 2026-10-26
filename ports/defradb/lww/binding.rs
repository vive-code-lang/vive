#[allow(unused_mut)]
mod generated {
    include!("vive_lww_generated.rs");
}

struct BytesHost;

impl generated::Host for BytesHost {
    type Byte = u8;

    fn byte_value(byte: &u8) -> u64 {
        u64::from(*byte)
    }
}

pub(super) enum Stage {
    Update = 0,
    Priority = 1,
    TiedValue = 2,
    Create = 3,
}

pub(super) enum Action {
    ReadPriority,
    ReadValue,
    RejectLower,
    RejectTie,
    Delete,
    Write,
}

pub(super) fn decide(
    stage: Stage,
    priority: u64,
    incoming_priority: u64,
    current: &[u8],
    incoming: &[u8],
) -> Action {
    let (_, action) =
        generated::evaluate::<BytesHost>(stage as u64, priority, incoming_priority, current, incoming);
    match action {
        0 => Action::ReadPriority,
        1 => Action::ReadValue,
        2 => Action::RejectLower,
        3 => Action::RejectTie,
        4 => Action::Delete,
        5 => Action::Write,
        _ => unreachable!(),
    }
}
