struct Owner(String);
fn consume(_:Owner) {}
fn main() { let x=Owner(String::from("owned")); consume(x); consume(x); }
