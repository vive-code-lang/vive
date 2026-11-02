pub fn can_be_ordered_by_index_shortcircuit(
    order_by: &OrderBy,
    index: &IndexDescription,
) -> (bool, bool) {
    if order_by.is_empty() || order_by.conditions.len() > index.fields.len() {
        return (false, false);
    }

    let first = &order_by.conditions[0];
    let first_index = &index.fields[0];
    if first.fields.len() != 1 || first.fields[0].as_str() != first_index.name.as_str() {
        return (false, false);
    }
    let reverse = (first.direction == OrderDirection::Desc) != first_index.descending;

    for (condition, indexed) in order_by.conditions[1..].iter().zip(&index.fields[1..]) {
        if condition.fields.len() != 1
            || condition.fields[0].as_str() != indexed.name.as_str()
            || ((condition.direction == OrderDirection::Desc) != indexed.descending) != reverse
        {
            return (false, false);
        }
    }

    (true, reverse)
}
