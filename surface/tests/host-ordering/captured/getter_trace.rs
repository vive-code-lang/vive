#[allow(dead_code)]
mod generated { include!("vive_order_trace.rs"); }
use std::cell::RefCell;

struct Order { conditions: Vec<Condition> }
struct Condition { fields: Vec<String>, desc: bool }
struct Index { fields: Vec<IndexField> }
struct IndexField { name: String, desc: bool }
thread_local! { static EVENTS: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) }; }
fn note(name: &'static str) { EVENTS.with(|t| t.borrow_mut().push(name)); }
struct Binding;
impl generated::Host for Binding {
    type Order = Order; type Condition = Condition; type Index = Index; type IndexField = IndexField;
    fn order_conditions(x: &Order) -> &[Condition] { note("order.conditions"); &x.conditions }
    fn condition_fields(x: &Condition) -> &[String] { note("condition.fields"); &x.fields }
    fn condition_desc(x: &Condition) -> bool { note("condition.desc"); x.desc }
    fn index_fields(x: &Index) -> &[IndexField] { note("index.fields"); &x.fields }
    fn indexfield_name(x: &IndexField) -> &str { note("indexfield.name"); &x.name }
    fn indexfield_desc(x: &IndexField) -> bool { note("indexfield.desc"); x.desc }
}
fn observe(name: &str, order: Order, index: Index) {
    EVENTS.with(|t| t.borrow_mut().clear());
    let tuple = generated::evaluate::<Binding>(&order, &index);
    let values = tuple.expect("valid host input returned no decision");
    EVENTS.with(|t| println!("{}\t{}\t{}\t{}",name,values.0,values.1,t.borrow().join(",")));
}
fn main() {
    include!("inputs.rs");
}
