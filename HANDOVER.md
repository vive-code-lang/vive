# Vive active handover

Continue on `main`. No owner pause or active native build hold applies. An owner-specific pause applies only to that owner’s agents; a shared revision guard applies to everyone using the guarded checkout.

For the current Surface task and its qualified evidence, next action and open scope, read [STATE](surface/STATE.md) and `active_work` in [PROGRESS.json](surface/PROGRESS.json). Use the owning module’s checkpoint for detailed progress; keep this file limited to current holds, entrypoints and recovery instructions.

Keep the active Core Lake cache. The owner’s atlas uses port 8791; port 8787 is occupied on that host. Follow the [coordination protocol](docs/agent-coordination.md#share-work-that-lands-or-needs-review) for published checkpoint notices; read back the notice. Keep credentials and `.local/` files outside Git and release assets.
