// 从真实启动器打开两种页面，确认切席后旧的专用内容已从页面移除。
const assert = require('node:assert/strict')
const { spawn } = require('node:child_process')
const { createInterface } = require('node:readline')
const { resolve } = require('node:path')
const { chromium } = require('../.tools/preview/node_modules/playwright-core')

async function withServer(module, count, check) {
  const args = ['-B', '-X', 'utf8', '-m', 'preview.' + module]
  if (module === 'solo') args.push('--no-browser')
  const proc = spawn('python', args, {cwd: resolve(__dirname, '..'), windowsHide: true, stdio: ['ignore','pipe','inherit']})
  let timer
  try {
    const links = await new Promise((accept, reject) => {
      timer = setTimeout(() => reject(Error('测试台启动超时')), 20000)
      const urls = []
      createInterface({input: proc.stdout}).on('line', line => {
        const link = line.match(/http:\/\/127\.0\.0\.1:\d+\/#[\w-]+$/)
        if (link) urls.push(link[0])
        if (urls.length === count) accept(urls)
      })
      proc.once('error', reject)
      proc.once('exit', code => reject(Error('启动程序已退出 ' + code)))
    })
    await check(links)
  } finally {
    clearTimeout(timer)
    proc.kill()
  }
}

async function main() {
  const browser = await chromium.launch({channel: 'msedge', headless: true})
  const errors = []
  const open = async link => {
    const p = await browser.newPage({viewport: {width: 390, height: 844}})
    p.setDefaultTimeout(10000)
    p.on('pageerror', e => errors.push(e))
    await p.goto(link)
    await p.waitForSelector('#mask', {state: 'hidden'})
    return p
  }
  async function party(p, seat, entered) {
    assert.deepEqual(await p.evaluate(() => Object.keys(v.private)), [seat])
    assert.equal(await p.locator('#authorPanel').count(), seat === 'J' ? 1 : 0)
    assert.equal(await p.locator('.role').count(), seat === 'J' && entered ? 4 : 0)
    if (seat === 'J') {
      assert.equal(await p.locator('#characters .entry').count(), 4)
      const doctor = await p.locator('#characters .entry').filter({hasText: '医生'}).innerText()
      assert.match(doctor, /当前身份 · 亲友/)
      assert.match(doctor, /无视友好 · 无/)
      assert.doesNotMatch(doctor, /友好 ≥ 2/)
      assert.match(doctor, entered ? /医院 · 存活/ : /候场/)
    } else {
      assert.equal(await p.locator('#secret').count(), 0)
      assert.equal(await p.evaluate(() => 'characters' in v), false)
    }
    assert(await p.evaluate(() => document.body.scrollWidth <= innerWidth))
  }
  try {
    await withServer('solo', 1, async ([link]) => {
      const page = await open(link)
      const ready = () => page.waitForSelector('body:not([inert])')
      async function viewAs(seat) {
        await page.selectOption('#viewer', seat)
        await ready()
      }
      await party(page, '0', false)
      await viewAs('J')
      await party(page, 'J', false)
      // 故意提供与位置不一致的展示数据，检验页面不从位置推断生死或补造指示物。
      const projection = await page.evaluate(() => {
        const saved = v
        try {
          v = structuredClone(saved)
          v.characters['医生'].loc = '医院'
          v.characters['医生'].live = false
          v.characters['医生'].tokens = {}
          render()
          return [...document.querySelectorAll('#characters .entry')].find(e=>e.innerText.includes('医生')).innerText
        } finally {
          v = saved
          render()
        }
      })
      assert.match(projection, /医院/)
      assert.doesNotMatch(projection, /存活|不安 0|友好 0/)
      assert(await page.locator('#submit').isHidden())
      await page.click('#secret summary')
      await viewAs('2')
      await party(page, '2', false)
      assert(await page.locator('header .primary').isHidden())
      await viewAs('')
      for (let i=0; i<2; i++) {
        await page.click('#demo')
        await ready()
      }
      await party(page, 'J', true)
      await page.click('#letters >> xpath=../summary')
      assert.match(await page.locator('#letters').innerText(), /斜向移动/)
      for (const seat of ['0', '1', '2']) {
        await viewAs(seat)
        await party(page, seat, true)
        assert.doesNotMatch(await page.locator('#letters').textContent(), /斜向移动/)
        assert(await page.locator('#letters').isHidden())
      }
      await viewAs('J')
      await party(page, 'J', true)
      assert.equal(await page.evaluate(() => v.turn), 3)
      await page.close()
    })
    await withServer('room', 4, async links => {
      const [j, a] = await Promise.all(links.slice(0,2).map(open))
      for (const p of [j,a]) assert.equal(await p.locator('#viewer').count(),0)
      await party(j, 'J', false)
      await party(a, '0', false)
      assert(await j.locator('#submit').isHidden())
      assert((await a.evaluate(() => ask({op:'view',viewer:'J'}))).error)
      await j.close()
      await a.close()
    })
    assert.deepEqual(errors, [])
    console.log('单机跟随与四席切换、剧作家候场和登场状态、切席后清除秘密、房间拒绝改席通过')
  } finally {
    await browser.close()
  }
}

main().catch(e => { console.error(e); process.exitCode=1 })
