# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Render the five captured IFR2 packets independently, one 16×16 tile at a time."""
import struct


def mixed(first, second):
    high = (2*(first >> 10) + (second >> 10))//3
    middle = (2*((first >> 5) & 31) + ((second >> 5) & 31))//3
    low = (2*(first & 31) + (second & 31))//3
    return (high << 10) | (middle << 5) | low


def pixels(packet, width, height):
    result = bytearray(width*height*2)
    warnings = []
    tiles = width//16 * (height//16)
    if packet[:4] != b'ifr2' or len(packet) < 8 + 8*tiles:
        raise ValueError('Incomplete 4XM intra tile packet')
    for tile in range(tiles):
        first, second, selectors = struct.unpack_from('<HHI', packet, 8+8*tile)
        if first & 0x8000:
            warnings.append('unk bit 1')
        if second & 0x8000:
            warnings.append('unk bit 2')
        colors = (first, second, mixed(first, second), mixed(second, first))
        tile_y, tile_x = divmod(tile, width//16)
        for y in range(16):
            for x in range(16):
                selector = (selectors >> (2*(x//4) + 8*(y//4))) & 3
                position = (tile_y*16+y)*width + tile_x*16+x
                struct.pack_into('<H', result, 2*position, colors[selector])
    return bytes(result), warnings
