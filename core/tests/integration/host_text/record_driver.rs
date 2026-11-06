// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod candidate {
    include!(env!("VIVE_TEXT_RECORD_MODULE"));
}

struct RecordHost;
impl candidate::Host for RecordHost {
    type ViveEsc_73_78_76_73_78_69_95_84_69_88_84 = u64;
    fn inline_text_value<'call>(input: &'call u64) -> u64 { *input }
}

fn main() {
    assert_eq!(candidate::evaluate::<RecordHost>(&7), Some(7));
}
