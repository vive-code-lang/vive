	.build_version macos, 11, 0
	.section	__TEXT,__text,regular,pure_instructions
	.globl	__RNvCslGUle9wI8n_4rabi5r_ref
	.p2align	2
__RNvCslGUle9wI8n_4rabi5r_ref:
	ldr	x8, [x0]
	ldr	x9, [x1]
	add	x0, x9, x8
	ret

	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0
lCPI1_0:
	.quad	1
	.quad	2
	.section	__TEXT,__text,regular,pure_instructions
	.globl	__RNvCslGUle9wI8n_4rabi8r_make24
	.p2align	2
__RNvCslGUle9wI8n_4rabi8r_make24:
	dup.2d	v0, x0
Lloh0:
	adrp	x9, lCPI1_0@PAGE
Lloh1:
	ldr	q1, [x9, lCPI1_0@PAGEOFF]
	add.2d	v0, v0, v1
	str	x0, [x8]
	stur	q0, [x8, #8]
	ret
	.loh AdrpLdr	Lloh0, Lloh1

	.globl	__RNvCslGUle9wI8n_4rabi8r_take16
	.p2align	2
__RNvCslGUle9wI8n_4rabi8r_take16:
	add	x0, x1, x0
	ret

	.globl	__RNvCslGUle9wI8n_4rabi8r_take24
	.p2align	2
__RNvCslGUle9wI8n_4rabi8r_take24:
	ldr	x8, [x0]
	ldr	x9, [x0, #16]
	add	x0, x9, x8
	ret

	.globl	__RNvCslGUle9wI8n_4rabi8r_take64
	.p2align	2
__RNvCslGUle9wI8n_4rabi8r_take64:
	ldr	x8, [x0]
	ldr	x9, [x0, #56]
	add	x0, x9, x8
	ret

	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0
lCPI5_0:
	.quad	1
	.quad	2
	.section	__TEXT,__text,regular,pure_instructions
	.globl	_c_make24
	.p2align	2
_c_make24:
	dup.2d	v0, x0
Lloh2:
	adrp	x9, lCPI5_0@PAGE
Lloh3:
	ldr	q1, [x9, lCPI5_0@PAGEOFF]
	add.2d	v0, v0, v1
	str	x0, [x8]
	stur	q0, [x8, #8]
	ret
	.loh AdrpLdr	Lloh2, Lloh3

	.globl	_c_take24
	.p2align	2
_c_take24:
	ldr	x8, [x0]
	ldr	x9, [x0, #16]
	add	x0, x9, x8
	ret

.subsections_via_symbols
