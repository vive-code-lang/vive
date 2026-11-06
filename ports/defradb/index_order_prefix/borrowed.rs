use crate::mapper::{OrderBy, OrderCondition, OrderDirection};
use schema::{IndexDescription, IndexedFieldDescription};

#[path = "vive_ordering_generated.rs"]
mod generated;

struct DefraHost;

impl generated::Host for DefraHost {
    type Order = OrderBy;
    type Condition = OrderCondition;
    type Index = IndexDescription;
    type IndexField = IndexedFieldDescription;

    #[inline]
    fn order_conditions(order: &OrderBy) -> &[OrderCondition] {
        &order.conditions
    }

    #[inline]
    fn condition_fields(condition: &OrderCondition) -> &[String] {
        &condition.fields
    }

    #[inline]
    fn condition_desc(condition: &OrderCondition) -> bool {
        condition.direction == OrderDirection::Desc
    }

    #[inline]
    fn index_fields(index: &IndexDescription) -> &[IndexedFieldDescription] {
        &index.fields
    }

    #[inline]
    fn indexfield_name(field: &IndexedFieldDescription) -> &str {
        field.name.as_str()
    }

    #[inline]
    fn indexfield_desc(field: &IndexedFieldDescription) -> bool {
        field.descending
    }
}

#[inline(always)]
pub(super) fn evaluate(order: &OrderBy, index: &IndexDescription) -> (bool, bool) {
    match generated::evaluate::<DefraHost>(order, index) {
        (true, 0) => (false, false),
        (true, 1) => (true, false),
        (true, 2) => (true, true),
        _ => unreachable!("invalid index ordering decision"),
    }
}
