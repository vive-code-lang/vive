-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.Native.Scan.Sources

def byteScans : String := include_str "std/byte_scans.vive"
def byteSearch : String := include_str "std/byte_search.vive"
def wordByteLanes : String := include_str "std/word_byte_lanes.vive"
def ieeeBits : String := include_str "std/ieee_bits.vive"
def ieeeFormats : String := include_str "std/ieee_formats.vive"

end Vive.Core.Native.Scan.Sources
