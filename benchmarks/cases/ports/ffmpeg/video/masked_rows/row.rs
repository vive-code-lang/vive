// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
include!("ranges.rs");

fn sample<const W: usize, const BIG: bool>(bytes: &[u8]) -> u64 {
    if W == 1 {
        u64::from(bytes[0])
    } else {
        let pair = [bytes[0], bytes[1]];
        u64::from(if BIG { u16::from_be_bytes(pair) } else { u16::from_le_bytes(pair) })
    }
}

fn store<const W: usize, const BIG: bool>(bytes: &mut [u8], value: u64) {
    if W == 1 {
        bytes[0] = value as u8;
    } else {
        let value = value as u16;
        bytes.copy_from_slice(&if BIG { value.to_be_bytes() } else { value.to_le_bytes() });
    }
}
