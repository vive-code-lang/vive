use super::{Func, Image, State, KEEP, TO_ABSENT, TO_AHEAD, TO_LIVE};

#[allow(unused_mut)]
mod generated {
    include!("vive_head_set_operand_generated.rs");
}

#[allow(unused_mut)]
mod composition {
    include!("vive_head_set_compose_generated.rs");
}

struct Host;
impl generated::Host for Host {}
impl composition::Host for Host {}

pub(super) enum Operand {
    Add(u64),
    Supersede,
    SupersedeAhead,
}

impl Operand {
    pub(super) fn function(self) -> Func {
        let (kind, priority) = match self {
            Self::Add(priority) => (0, Some(priority)),
            Self::Supersede => (1, None),
            Self::SupersedeAhead => (2, None),
        };
        let (true, absent, ahead, live) = generated::evaluate::<Host>(kind) else {
            unreachable!("all head-set operations have images")
        };
        let image = |tag: u64| match tag as u8 {
            KEEP => Image::Keep,
            TO_ABSENT => Image::To(State::Absent),
            TO_AHEAD => Image::To(State::Ahead),
            TO_LIVE => Image::To(State::Live(priority.expect("a live image has an add priority"))),
            _ => unreachable!("unknown head-set image"),
        };
        Func { absent: image(absent), ahead: image(ahead), live: image(live) }
    }
}

pub(super) fn compose(first: Func, next: Func) -> Func {
    let select = |slot: u8, image: Image| {
        let (true, source) = composition::evaluate::<Host>(
            slot.into(), image.tag().into(), next.absent.tag().into(),
            next.ahead.tag().into(), next.live.tag().into(),
        ) else {
            unreachable!("all head-set images have a composition source")
        };
        [image, next.absent, next.ahead, next.live][source as usize]
    };
    Func {
        absent: select(TO_ABSENT, first.absent),
        ahead: select(TO_AHEAD, first.ahead),
        live: select(TO_LIVE, first.live),
    }
}
