// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::cell::Cell;
use std::fmt::Display;

struct Binding;

// Keep every value alive even when the getter selects new text.
struct Field<T> {
    values: Vec<T>,
    next: Cell<usize>,
    flag: bool,
}

impl<T: Display> Field<T> {
    fn new(values: Vec<T>, flag: bool) -> Self {
        Self { values, next: Cell::new(0), flag }
    }

    fn read(&self, key: &str) -> &T {
        let n = self.next.get();
        let value = &self.values[n];
        if self.values.len() > 1 {
            self.next.set(n + 1);
            print!("{key}={value}\t");
        } else {
            print!("{key}\t");
        }
        value
    }

    fn flag(&self, key: &str) -> bool {
        if self.values.len() > 1 {
            print!("{key}={}\t", self.flag);
        } else {
            print!("{key}\t");
        }
        self.flag
    }
}

macro_rules! scalar {
    ($name:ident, $value:ident, $ready:ident) => {
        type $name = Field<u64>;
        fn $value(x: &Self::$name) -> u64 { *x.read(concat!(stringify!($name), ".value")) }
        fn $ready(x: &Self::$name) -> bool { x.flag(concat!(stringify!($name), ".ready")) }
    };
}

fn see<T>(key: &str, value: T) -> T {
    print!("{key}\t");
    value
}

macro_rules! schema {
    (row) => { scalar!(Row, row_value, row_ready); };
    (root) => {
        scalar!(Child, child_value, child_ready);
        scalar!(Twin, twin_value, twin_ready);
        type Root = (Self::Child, Self::Twin);
        fn root_primary(x: &Self::Root) -> &Self::Child { see("Root.primary", &x.0) }
        fn root_mirror(x: &Self::Root) -> &Self::Twin { see("Root.mirror", &x.1) }
    };
    (envelope) => {
        schema!(root);
        type Envelope = Self::Root;
        fn envelope_root(x: &Self::Envelope) -> &Self::Root { see("Envelope.root", x) }
    };
    (store) => {
        schema!(row);
        scalar!(Twin, twin_value, twin_ready);
        type Store = (Vec<Self::Row>, Vec<Self::Twin>);
        fn store_rows(x: &Self::Store) -> &[Self::Row] { see("Store.rows", &x.0) }
        fn store_mirrors(x: &Self::Store) -> &[Self::Twin] { see("Store.mirrors", &x.1) }
    };
    (order) => {
        type Order = Vec<Self::Condition>;
        type Condition = (Vec<String>, bool);
        fn order_conditions(x: &Self::Order) -> &[Self::Condition] { see("Order.conditions", x) }
        fn condition_fields(x: &Self::Condition) -> &[String] { see("Condition.fields", &x.0) }
        fn condition_desc(x: &Self::Condition) -> bool { see("Condition.desc", x.1) }
    };
    (text) => {
        schema!(order);
        type Index = Vec<Self::IndexField>;
        type IndexField = Field<String>;
        fn index_fields(x: &Self::Index) -> &[Self::IndexField] { see("Index.fields", x) }
        fn indexfield_name(x: &Self::IndexField) -> &str { x.read("IndexField.name") }
        fn indexfield_desc(x: &Self::IndexField) -> bool { x.flag("IndexField.desc") }
    };
}

macro_rules! bindings {
    ($fields:ident, $($name:ident),+) => {
        $(pub mod $name;
          impl $name::Host for Binding { schema!($fields); })+
    };
}

bindings!(row, row_run, row_repeated);
bindings!(root, paths_run, paths_repeated, paths_two);
bindings!(envelope, paths_deep);
bindings!(store, slices_words, slices_mirror, slices_repeated);
bindings!(order, slices_run, slices_count);
bindings!(text, text_run, text_different, text_same);
