#[allow(dead_code, non_snake_case)]
mod bindings { include!(env!("VIVE_HOST_OWNED_API")); }

use bindings::{Call, Document};
use std::fs::File;
use std::io::{self, Read};

fn get(doc: &Document, slot: u64, mode: u64, at: u64) -> Option<u64> {
    match doc.get(slot, mode, at) {
        Call::Success((_, _, _, value)) => Some(value),
        Call::Refused(_) => None,
        Call::NoTransfer(_) => unreachable!(),
    }
}

fn show(doc: &Document, slot: u64) -> String {
    if get(doc, slot, 0, 0).is_some() { return "null".into() }
    if let Some(value) = get(doc, slot, 1, 0) { return format!("int({})", value as i64) }
    if let Some(value) = get(doc, slot, 2, 0) { return format!("bool({})", value != 0) }
    if let Some(size) = get(doc, slot, 3, 0) {
        let mut hex = String::from("text(");
        for i in 0..size {
            use std::fmt::Write;
            write!(hex, "{:02x}", get(doc, slot, 4, i).unwrap()).unwrap();
        }
        hex.push(')');
        return hex;
    }
    "absent".into()
}

fn read_frame(path: &str) -> io::Result<Vec<u8>> {
    let input: Box<dyn Read> = if path == "-" { Box::new(io::stdin()) } else { Box::new(File::open(path)?) };
    let mut frame = Vec::new();
    input.take(66).read_to_end(&mut frame)?;
    Ok(frame)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.is_empty() || args.len() % 2 != 0 {
        return Err("expected SLOT FILE [SLOT FILE ...], use - for standard input".into());
    }
    let Call::Success((_, mut document)) = Document::new(2) else {
        return Err("could not allocate document".into());
    };
    for step in args.chunks_exact(2) {
        let slot = step[0].parse::<u64>()?;
        let mut frame = read_frame(&step[1])?;
        let outcome = match document.put(slot, &frame) {
            Call::Success(_) => "ok".to_owned(),
            Call::Refused((_, reason)) => format!("refused({reason})"),
            Call::NoTransfer(_) => unreachable!(),
        };
        frame.fill(0xa5);
        drop(frame);
        println!("{outcome}\t{}\t{}", show(&document, 0), show(&document, 1));
    }
    Ok(())
}
