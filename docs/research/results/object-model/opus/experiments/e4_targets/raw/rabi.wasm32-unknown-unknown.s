	.file	"rabi.4133edca543fdc9-cgu.0"
	.functype	_RNvCslGUle9wI8n_4rabi5r_ref (i32, i32) -> (i64)
	.functype	_RNvCslGUle9wI8n_4rabi8r_make24 (i32, i64) -> ()
	.functype	_RNvCslGUle9wI8n_4rabi8r_take16 (i64, i64) -> (i64)
	.functype	_RNvCslGUle9wI8n_4rabi8r_take24 (i32) -> (i64)
	.functype	_RNvCslGUle9wI8n_4rabi8r_take64 (i32) -> (i64)
	.functype	c_make24 (i32, i64) -> ()
	.functype	c_take24 (i32) -> (i64)
	.section	.text._RNvCslGUle9wI8n_4rabi5r_ref,"",@
	.globl	_RNvCslGUle9wI8n_4rabi5r_ref
	.type	_RNvCslGUle9wI8n_4rabi5r_ref,@function
_RNvCslGUle9wI8n_4rabi5r_ref:
	.functype	_RNvCslGUle9wI8n_4rabi5r_ref (i32, i32) -> (i64)
	local.get	1
	i64.load	0
	local.get	0
	i64.load	0
	i64.add 
	end_function

	.section	.text._RNvCslGUle9wI8n_4rabi8r_make24,"",@
	.globl	_RNvCslGUle9wI8n_4rabi8r_make24
	.type	_RNvCslGUle9wI8n_4rabi8r_make24,@function
_RNvCslGUle9wI8n_4rabi8r_make24:
	.functype	_RNvCslGUle9wI8n_4rabi8r_make24 (i32, i64) -> ()
	local.get	0
	local.get	1
	i64.store	0
	local.get	0
	local.get	1
	i64.const	2
	i64.add 
	i64.store	16
	local.get	0
	local.get	1
	i64.const	1
	i64.add 
	i64.store	8
	end_function

	.section	.text._RNvCslGUle9wI8n_4rabi8r_take16,"",@
	.globl	_RNvCslGUle9wI8n_4rabi8r_take16
	.type	_RNvCslGUle9wI8n_4rabi8r_take16,@function
_RNvCslGUle9wI8n_4rabi8r_take16:
	.functype	_RNvCslGUle9wI8n_4rabi8r_take16 (i64, i64) -> (i64)
	local.get	1
	local.get	0
	i64.add 
	end_function

	.section	.text._RNvCslGUle9wI8n_4rabi8r_take24,"",@
	.globl	_RNvCslGUle9wI8n_4rabi8r_take24
	.type	_RNvCslGUle9wI8n_4rabi8r_take24,@function
_RNvCslGUle9wI8n_4rabi8r_take24:
	.functype	_RNvCslGUle9wI8n_4rabi8r_take24 (i32) -> (i64)
	local.get	0
	i64.load	16
	local.get	0
	i64.load	0
	i64.add 
	end_function

	.section	.text._RNvCslGUle9wI8n_4rabi8r_take64,"",@
	.globl	_RNvCslGUle9wI8n_4rabi8r_take64
	.type	_RNvCslGUle9wI8n_4rabi8r_take64,@function
_RNvCslGUle9wI8n_4rabi8r_take64:
	.functype	_RNvCslGUle9wI8n_4rabi8r_take64 (i32) -> (i64)
	local.get	0
	i64.load	56
	local.get	0
	i64.load	0
	i64.add 
	end_function

	.section	.text.c_make24,"",@
	.globl	c_make24
	.type	c_make24,@function
c_make24:
	.functype	c_make24 (i32, i64) -> ()
	local.get	0
	local.get	1
	i64.store	0
	local.get	0
	local.get	1
	i64.const	2
	i64.add 
	i64.store	16
	local.get	0
	local.get	1
	i64.const	1
	i64.add 
	i64.store	8
	end_function

	.section	.text.c_take24,"",@
	.globl	c_take24
	.type	c_take24,@function
c_take24:
	.functype	c_take24 (i32) -> (i64)
	local.get	0
	i64.load	16
	local.get	0
	i64.load	0
	i64.add 
	end_function

	.ident	"rustc version 1.98.0 (88d9e12ae 2026-08-18)"
	.section	.custom_section.producers,"",@
	.int8	1
	.int8	12
	.ascii	"processed-by"
	.int8	1
	.int8	5
	.ascii	"rustc"
	.int8	29
	.ascii	"1.98.0 (88d9e12ae 2026-08-18)"
	.section	.text.c_take24,"",@
	.section	.custom_section.target_features,"",@
	.int8	8
	.int8	43
	.int8	11
	.ascii	"bulk-memory"
	.int8	43
	.int8	15
	.ascii	"bulk-memory-opt"
	.int8	43
	.int8	22
	.ascii	"call-indirect-overlong"
	.int8	43
	.int8	10
	.ascii	"multivalue"
	.int8	43
	.int8	15
	.ascii	"mutable-globals"
	.int8	43
	.int8	19
	.ascii	"nontrapping-fptoint"
	.int8	43
	.int8	15
	.ascii	"reference-types"
	.int8	43
	.int8	8
	.ascii	"sign-ext"
	.section	.text.c_take24,"",@
