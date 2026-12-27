const assert = require('node:assert/strict')
const { spawn } = require('node:child_process')
const { resolve } = require('node:path')
const { createInterface } = require('node:readline')
const { chromium } = require('../.tools/preview/node_modules/playwright-core')

function linkFrom(server) {
  return new Promise((accept, reject) => {
    const timer = setTimeout(() => reject(Error('单机测试台启动超时')), 20000)
    const lines = createInterface({ input: server.stdout })
    server.once('error', reject)
    server.once('exit', code => {
      clearTimeout(timer)
      reject(Error('单机测试台已退出 ' + code))
    })
    lines.on('line', line => {
      if (/^http:\/\/127\.0\.0\.1:\d+\/#[\w-]+$/.test(line)) {
        clearTimeout(timer)
        accept(new URL(line))
      }
    })
  })
}

async function check(browser, link) {
  const errors = []
  const page = await browser.newPage()
  page.setDefaultTimeout(15000)
  page.on('pageerror', e => errors.push(e))
  page.on('request', req => assert.equal(new URL(req.url()).origin, link.origin))
  const api = link.origin + '/solo'
  const auth = { Authorization: 'Bearer ' + link.hash.slice(1) }
  for (const headers of [{}, { Authorization: 'Bearer wrong' }, { ...auth, Origin: 'http://localhost' }]) {
    const res = await fetch(api, { method: 'POST', headers, body: '{"op":"catalog"}' })
    assert.equal(res.status, 403)
  }
  assert.equal((await fetch(api, { method: 'POST', headers: auth, body: 'null' })).status, 400)
  assert(!(await (await fetch(link.origin)).text()).includes(link.hash.slice(1)))
  await page.goto(link.href)
  await page.waitForSelector('#mask', { state: 'hidden' })
  assert.equal(page.url(), link.origin + '/')
  const ready = () => page.waitForSelector('body:not([inert])')
  const click = async selector => {
    await page.click(selector)
    await ready()
  }
  const select = async (selector, value) => {
    await page.selectOption(selector, value)
    await ready()
  }
  const pick = async () => {
    await click('#options button[data-i="0"]')
    await click('#submit')
  }

  const initial = await page.evaluate(() => v)
  assert.equal(initial.pc, '选队长')
  await pick()
  assert(await page.locator('#demo').isHidden())
  await click('#undo')
  assert.deepEqual(await page.evaluate(() => v), initial)
  await pick()
  await pick()
  await pick()
  assert.equal(await page.locator('.pair').count(), 3)
  assert.equal(await page.locator('.person').count(), 4)
  const before = await page.evaluate(() => v)
  await click('#submit')
  assert.equal(await page.locator('.pair').count(), 1)
  await click('#undo')
  assert.deepEqual(await page.evaluate(() => v), before)
  await click('header .primary')
  await page.fill('input[type=number]', '0')
  await click('#launch')
  assert(await page.locator('#edit').isVisible())
  assert(await page.locator('#err').innerText())
  assert.deepEqual(await page.evaluate(() => ask({ op: 'page', page: 0 })), before)
  await page.fill('input[type=number]', '3')
  await select('select[onchange^="changeRule(-1"]', 'FS.R2')
  await click('button[onclick="distribute()"]')
  await click('#launch')
  assert.match(await page.locator('#hero').innerText(), /共 3 轮/)
  assert(await page.locator('#demo').isHidden())
  console.log('单机鉴权、手选、放置、撤回、非法开局保留旧局及自编剧本通过')

  for (const mod of ['FS', 'BTX', 'BTX+', 'WM', 'MC', 'MZ', 'HSA', 'AHR', 'LL']) {
    await click('header .primary')
    await select('#module', mod)
    await click('#launch')
    assert(await page.locator('#edit').isHidden(), await page.locator('#err').textContent())
    assert.equal(await page.evaluate(() => data.pub.m), mod)
    assert(await page.locator('#demo').isVisible())
    const result = await page.evaluate(async () => {
      for (let step = 0; step < 100 && v.canDemo; step++) {
        const turn = v.turn
        await go('demo')
        if ($('error').textContent) throw Error($('error').textContent)
        if (turn + 1 !== v.turn) throw Error('样例没有推进一步')
      }
      return { count: v.turn - 1, winner: v.winner }
    })
    assert(result.count > 0 && result.winner.length, mod)
    assert.match(await page.locator('#task').textContent(), /获胜/)
    await click('#undo')
    await click('#demo')
    assert.deepEqual(await page.evaluate(() => v.winner), result.winner)
    console.log(mod, result.count, '步', result.winner.join('、'), '获胜')
  }
  await page.setViewportSize({ width: 390, height: 844 })
  assert(await page.evaluate(() => document.body.scrollWidth <= innerWidth))
  assert.deepEqual(errors, [])
}

async function main() {
  const server = spawn('python', ['-B', '-X', 'utf8', '-m', 'preview.solo', '--no-browser'], {
    cwd: resolve(__dirname, '..'), windowsHide: true, stdio: ['ignore', 'pipe', 'inherit']
  })
  try {
    const link = await linkFrom(server)
    const browser = await chromium.launch({ channel: 'msedge', headless: true })
    try {
      await check(browser, link)
    } finally {
      await browser.close()
    }
  } finally {
    server.kill()
  }
}

main().catch(e => { console.error(e); process.exitCode = 1 })
