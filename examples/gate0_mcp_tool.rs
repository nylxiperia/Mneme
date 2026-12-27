//! Minimal local stdio MCP tool server binary for Gate-0 real-process wire tests.

use mneme::gate0::mcp_wire::serve_oracle_mcp_io;
use mneme::gate0::oracle::{ExternalTruthOracle, OracleFaults};
use std::io::{self, BufReader, BufWriter};

fn main() -> Result<(), String> {
    let mut faults = OracleFaults::default();
    for arg in std::env::args().skip(1) {
        if arg == "--drop-first-pay-ack" {
            faults.drop_pay_charge_ack_on_calls.insert(1);
        }
    }
    let mut oracle = ExternalTruthOracle::new(faults);
    oracle.set_sku_stock("SKU-1", 5);
    let stdin = io::stdin();
    let stdout = io::stdout();
    serve_oracle_mcp_io(
        BufReader::new(stdin.lock()),
        BufWriter::new(stdout.lock()),
        &mut oracle,
    )
}
