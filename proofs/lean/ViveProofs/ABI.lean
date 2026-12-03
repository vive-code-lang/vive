-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Publication
import ViveProofs.ABI.Routes
import ViveProofs.ABI.Packages.Native

/-! # Public native calling conventions

`ABI.callable_exit` connects the wrapper prepared by the native compiler
to its result publication plan. `Inputs.certify` checks the recursive
input domains, tags and padding on both the Reference procedure and the
worker graph prepared for native export. `Routes.both` certifies the
Core texts emitted for inline and shared Surface calls against the
same nominal layout. `Packages.host` compares a package host recipe
with its declared public entry contract. `Packages.emit` checks the
complete resulting C wrapper and proves its input and destination tests
before the worker call and its publication afterward. -/
