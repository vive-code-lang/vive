//! Readable-symbol code-generation probe using the actual query/schema types.

pub use query::mapper;
use mapper::OrderBy;
use schema::IndexDescription;

mod original {
    use crate::mapper::{OrderBy, OrderDirection};
    use schema::IndexDescription;
    include!("original_helper.rs");
}

mod early_reject {
    use crate::mapper::{OrderBy, OrderDirection};
    use schema::IndexDescription;
    include!("early_reject.rs");
}

#[path = "ordering_pilot.rs"]
mod generated_adapter;

#[unsafe(no_mangle)]
pub extern "Rust" fn ordering_probe_original(
    order: &OrderBy,
    index: &IndexDescription,
) -> (bool, bool) {
    original::can_be_ordered_by_index(order, index)
}

#[unsafe(no_mangle)]
pub extern "Rust" fn ordering_probe_early_reject(
    order: &OrderBy,
    index: &IndexDescription,
) -> (bool, bool) {
    early_reject::can_be_ordered_by_index_shortcircuit(order, index)
}

#[unsafe(no_mangle)]
pub extern "Rust" fn ordering_probe_generated(
    order: &OrderBy,
    index: &IndexDescription,
) -> (bool, bool) {
    generated_adapter::evaluate(order, index)
}

include!("helper_driver.rs");
