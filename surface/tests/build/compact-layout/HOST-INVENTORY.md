# Host package inventory correction

The first receiver at `e7d1295d5` stopped before target commands because it
assumed `dpkg-query`. The actual host is Manjaro and uses `pacman`. Preserve the
original child/supervisor exit 1; no native result arose from that attempt.

Before the next target run, Root approved a read-only host adaptation. Record
actual package ownership, installed version, declared license identifiers and
available license-text paths using pacman. This host's glibc package declares
GPL-2.0-or-later/LGPL-2.1-or-later, but its installed file list contains no license
text and the separate licenses package is absent. Keep that absence and the
actual command results explicit. Do not fabricate text, install packages or
relicense the platform dependency as part of a library layout experiment.

The frozen plan's dependency/license inventory must describe this incomplete
installed state. Bounded behavior, dynamic-interface, mapping and delivered-file
checks can proceed; the missing platform license-text gate remains **open**.
A passed bounded native/layout cohort is not a completed deployment or license
closure. The platform library is inventoried separately and is not delivered in
these Vive bundles. Exact platform dependency identities, package declarations
and the complete delivered bundle (including Vive notices) remain mandatory.
Numerical oracles, paired inputs and all functional/interface checks are unchanged.
